/* Chicago 'L' track map through time.
   Data: data/history.json (segments, routes, dated periods and sourced events),
         data/tracks.geojson (one feature per piece of track, keyed to a segment; a few carry their own
                             `from` / `to` dates where an older track layout is drawn, see pipeline/layouts.py),
         data/stations.geojson (one point per station per period of being open). */
(() => {
'use strict';

// ---------- dates: integer days since 1970-01-01 (UTC) ----------
const DAY = 86400000;
const toDay = iso => { const [y, m = 1, d = 1] = iso.split('-').map(Number); return Math.round(Date.UTC(y, m - 1, d) / DAY); };
const toISO = day => new Date(day * DAY).toISOString().slice(0, 10);
const MONTHS = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
const fmt = (day, precision) => {
  const d = new Date(day * DAY);
  if (precision === 'year') return String(d.getUTCFullYear());
  if (precision === 'month') return `${MONTHS[d.getUTCMonth()]} ${d.getUTCFullYear()}`;
  return `${d.getUTCDate()} ${MONTHS[d.getUTCMonth()]} ${d.getUTCFullYear()}`;
};
const fmtShort = day => { const d = new Date(day * DAY); return `${d.getUTCDate()} ${MONTHS[d.getUTCMonth()].slice(0, 3)} ${d.getUTCFullYear()}`; };
const addMonths = (day, n) => { const d = new Date(day * DAY); const dom = d.getUTCDate(); d.setUTCDate(1); d.setUTCMonth(d.getUTCMonth() + n); const last = new Date(Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 0)).getUTCDate(); d.setUTCDate(Math.min(dom, last)); return Math.round(d.getTime() / DAY); };
const TODAY = Math.floor(Date.now() / DAY);
const FOREVER = 9999999;
const CTA_DAY = toDay('1947-10-01');
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const miles = m => m / 1609.344;

// ---------- state ----------
let H, TRACKS, STATIONS, map;
let segs = {};            // id -> {name, len, periods:[{f,t,s,r}], events:[...]}
let keys = [];            // [{k, seg, g, len, main, from, to}]: from/to bound a track drawn only for part of its segment's life
let layouts = new Map();  // layout id -> {day, snap, ev (the sourced event that switches the drawing), owner, segs}
let stationList = [];     // [{id,name,periods:[[o,c]], lon, lat, ...}]
let changeDays = [];      // sorted days on which anything changes
let allEvents = [];       // [{day, kind, ...}] for the ruler and ledger
let T0, T1;               // timeline limits (days)
const S = { day: TODAY, prev: null, mode: 'browse', step: '5y', playing: false };
let lastSig = '';

// ---------- model ----------
function periodAt(seg, day) {
  for (const p of seg.periods) if (p.f <= day && day < p.t) return p;
  return null;
}
function routesFor(p, g) {
  if (!p || !p.r) return [];
  if (Array.isArray(p.r)) return p.r;
  return p.r[g] || p.r['*'] || [];
}
function keyState(key, day) {
  if (day < key.from || day >= key.to) return null;
  const p = periodAt(segs[key.seg], day);
  if (!p) return null;
  return { s: p.s, r: routesFor(p, key.g) };
}
// a route change worth flagging: colours differ, and it is not just the 1947 switch from owner colours to route colours
const realShift = (r0, r1, fromDay) => fromDay >= CTA_DAY && colorsOf(r0).slice().sort().join() !== colorsOf(r1).slice().sort().join();
const colorsOf = r => [...new Set(r.map(id => (H.routes[id] || {}).color || '#444'))];

function prepare() {
  for (const [id, s] of Object.entries(H.segments)) {
    segs[id] = { id, ...s, periods: s.periods.map(p => ({ ...p, f: toDay(p.f), t: p.t ? toDay(p.t) : FOREVER })).sort((a, b) => a.f - b.f),
      events: (s.events || []).map(e => ({ ...e, day: toDay(e.d) })).sort((a, b) => a.day - b.day) };
  }
  const km = new Map();
  for (const f of TRACKS.features) {
    const p = f.properties;
    let e = km.get(p.k); if (!e) { e = { k: p.k, seg: p.seg, g: p.g || '', len: 0, main: 0, from: p.from ? toDay(p.from) : -FOREVER, to: p.to ? toDay(p.to) : FOREVER }; km.set(p.k, e); }
    e.len += p.len || 0; if (p.kind === 'main') e.main += p.len || 0;
  }
  keys = [...km.values()].filter(k => segs[k.seg]);
  const sm = new Map();
  for (const f of STATIONS.features) {
    const p = f.properties;
    let e = sm.get(p.id); if (!e) { e = { ...p, periods: [], lon: f.geometry.coordinates[0], lat: f.geometry.coordinates[1] }; sm.set(p.id, e); }
    if (!e.periods.some(q => q[0] === p.o && q[1] === p.c)) e.periods.push([p.o, p.c]);   // one station can have several points: its marker follows the track of the day
  }
  stationList = [...sm.values()];
  for (const s of stationList) { s.periods.sort((a, b) => a[0] - b[0]); s.segList = (s.segs || s.seg || '').split(','); }

  const days = new Set();
  for (const s of Object.values(segs)) for (const p of s.periods) { days.add(p.f); if (p.t < FOREVER) days.add(p.t); }
  for (const s of stationList) for (const [o, c] of s.periods) { days.add(o); if (c < FOREVER) days.add(c); }
  for (const k of keys) { if (k.from > -FOREVER) days.add(k.from); if (k.to < FOREVER) days.add(k.to); }
  for (const s of Object.values(segs)) for (const l of s.layout || []) {
    let e = layouts.get(l.id);
    if (!e) { const owner = segs[l.seg]; e = { day: toDay(l.d), snap: l.snap ? toDay(l.snap) : null, text: l.text, place: l.place, owner, ev: owner && owner.events.find(x => x.layout === l.id), segs: [] }; layouts.set(l.id, e); }
    e.segs.push(s.id);
  }
  changeDays = [...days].filter(d => d <= TODAY).sort((a, b) => a - b);
  T0 = toDay(H.meta.start) - 200; T1 = TODAY;

  // events for the ruler
  for (const s of Object.values(segs)) {
    let prev = null;
    for (const p of s.periods) {
      if (p.f > TODAY) continue;
      const was = prev && prev.t === p.f ? prev.s : null;
      if (p.s === 'service' && was !== 'service') allEvents.push({ day: p.f, sign: 1, w: s.len });
      if (was === 'service' && p.s !== 'service') allEvents.push({ day: p.f, sign: -1, w: s.len });
      prev = p;
    }
    const last = s.periods[s.periods.length - 1];
    for (const p of s.periods) if (p.s === 'service' && p.t < FOREVER && p.t <= TODAY && !s.periods.some(q => q.f === p.t)) allEvents.push({ day: p.t, sign: -1, w: s.len });
  }
}

// ---------- map ----------
const BASE = 'https://tiles.openfreemap.org';
function baseStyle() {
  const road = (id, classes, color, w, minzoom) => ({ id, type: 'line', source: 'omt', 'source-layer': 'transportation', minzoom,
    filter: ['all', ['in', ['get', 'class'], ['literal', classes]], ['!=', ['get', 'brunnel'], 'tunnel']],
    paint: { 'line-color': color, 'line-width': w } });
  return {
    version: 8,
    glyphs: BASE + '/fonts/{fontstack}/{range}.pbf',
    sources: {
      omt: { type: 'vector', url: BASE + '/planet', attribution: '<a href="https://openfreemap.org">OpenFreeMap</a> © <a href="https://www.openmaptiles.org/">OpenMapTiles</a> Data © <a href="https://www.openstreetmap.org/copyright">OpenStreetMap contributors</a>' },
    },
    layers: [
      { id: 'bg', type: 'background', paint: { 'background-color': '#f2f4f3' } },
      { id: 'park', type: 'fill', source: 'omt', 'source-layer': 'park', paint: { 'fill-color': '#e6ece4' } },
      { id: 'water', type: 'fill', source: 'omt', 'source-layer': 'water', paint: { 'fill-color': '#cfdfe7' } },
      { id: 'waterway', type: 'line', source: 'omt', 'source-layer': 'waterway', paint: { 'line-color': '#cfdfe7', 'line-width': 1.5 } },
      { id: 'aeroway', type: 'line', source: 'omt', 'source-layer': 'aeroway', minzoom: 11, paint: { 'line-color': '#dfe4e6', 'line-width': ['interpolate', ['linear'], ['zoom'], 11, 1, 15, 8] } },
      road('rd-minor', ['minor', 'service', 'tertiary'], '#dde2e4', ['interpolate', ['linear'], ['zoom'], 12, 0.4, 16, 1.6], 12.5),
      road('rd-major', ['secondary', 'primary', 'trunk'], '#d3d9dc', ['interpolate', ['linear'], ['zoom'], 10, 0.5, 16, 3], 10),
      road('rd-mway', ['motorway'], '#d6dcdf', ['interpolate', ['linear'], ['zoom'], 8, 0.6, 16, 5], 8),
      { id: 'rail-other', type: 'line', source: 'omt', 'source-layer': 'transportation', minzoom: 11,
        filter: ['all', ['==', ['get', 'class'], 'rail'], ['!=', ['get', 'brunnel'], 'tunnel']],
        paint: { 'line-color': '#c9cfd2', 'line-width': 0.7, 'line-dasharray': [6, 2] } },
      { id: 'rd-label', type: 'symbol', source: 'omt', 'source-layer': 'transportation_name', minzoom: 13.2,
        filter: ['in', ['get', 'class'], ['literal', ['minor', 'tertiary', 'secondary', 'primary', 'trunk']]],
        layout: { 'symbol-placement': 'line', 'text-field': ['get', 'name'], 'text-font': ['Noto Sans Regular'], 'text-size': ['interpolate', ['linear'], ['zoom'], 13, 9, 17, 12], 'symbol-spacing': 420 },
        paint: { 'text-color': '#9aa5ab', 'text-halo-color': '#f2f4f3', 'text-halo-width': 1.2 } },
      { id: 'place', type: 'symbol', source: 'omt', 'source-layer': 'place', maxzoom: 13.5,
        filter: ['in', ['get', 'class'], ['literal', ['city', 'town', 'village', 'suburb']]],
        layout: { 'text-field': ['get', 'name'], 'text-font': ['Noto Sans Regular'], 'text-size': ['match', ['get', 'class'], 'city', 15, 'town', 12, 10.5], 'text-letter-spacing': 0.08 },
        paint: { 'text-color': '#8b979d', 'text-halo-color': '#f2f4f3', 'text-halo-width': 1.4 } },
    ],
  };
}

// Photo overlays the viewer can switch on. Add a source here and it appears in the "Photo overlay" menu.
// Photo overlays. ISGS layers are georeferenced image services of the Illinois State Geological Survey
// (checked over Chicago on 2026-12-06); px = ground size of one pixel, which decides whether single tracks show.
const ISGS = (id, name, maxzoom) => ({ id: 'isgs' + id, name, tileSize: 512, maxzoom,
  tiles: `https://data.isgs.illinois.edu/arcgis/rest/services/Imagery/${id}/ImageServer/exportImage?bbox={bbox-epsg-3857}&bboxSR=3857&imageSR=3857&size=512,512&format=jpg&f=image`,
  attribution: 'Aerial photography: Illinois State Geological Survey' });
const OVERLAYS = [
  ISGS('IL_Cook_1938_39', '1938–39 aerial survey', 18),   // ~0.7 m px
  ISGS('IL_CUA_1988', '1988 aerial survey', 18),          // 0.5 m px
  ISGS('IL_NAPP_1998', '1998 aerial survey', 17),         // 1 m px
  ISGS('IL_Cook_2005', '2005 aerial survey', 19),         // 0.3 m px
  ISGS('IL_Cook_2008', '2008 aerial survey', 20),         // 0.15 m px from here on
  ISGS('IL_Cook_2009', '2009 aerial survey', 20),
  ISGS('IL_Cook_2010', '2010 aerial survey', 20),
  ISGS('IL_Cook_2011', '2011 aerial survey', 20),
  ISGS('IL_Cook_2012', '2012 aerial survey', 20),
  ISGS('IL_Cook_2013', '2013 aerial survey', 20),
  ISGS('IL_Cook_2014', '2014 aerial survey', 20),
  ISGS('IL_Cook_2015', '2015 aerial survey', 20),
  ISGS('IL_Cook_2016', '2016 aerial survey', 20),
  ISGS('IL_Cook_2018', '2018 aerial survey', 20),
  { id: 'usgsnow', name: 'Present day (USGS)', tileSize: 256, maxzoom: 16,
    tiles: 'https://basemap.nationalmap.gov/arcgis/rest/services/USGSImageryOnly/MapServer/tile/{z}/{y}/{x}',
    attribution: 'Imagery: U.S. Geological Survey' },
];
const W = (k = 1) => ['interpolate', ['exponential', 1.6], ['zoom'], 9, ['*', k, ['match', ['get', 'kind'], 'main', 1.3, 0.5]], 13, ['*', k, ['match', ['get', 'kind'], 'main', 1.5, 0.8]], 16, ['*', k, ['match', ['get', 'kind'], 'main', 2.2, 1.6]], 19, ['*', k, 5]];
const MAXN = 5;
const NONE = ['==', ['get', 'k'], '\u0000'];

function addLayers() {
  for (const o of OVERLAYS) {
    map.addSource('ov-' + o.id, { type: 'raster', tileSize: o.tileSize, minzoom: 9, maxzoom: o.maxzoom, tiles: [o.tiles], attribution: o.attribution });
    map.addLayer({ id: 'ov-' + o.id, type: 'raster', source: 'ov-' + o.id, layout: { visibility: 'none' }, paint: { 'raster-opacity': 0.85 } }, 'rd-label');
  }
  map.addSource('tracks', { type: 'geojson', data: TRACKS, tolerance: 0.15, buffer: 64 });
  map.addSource('stations', { type: 'geojson', data: STATIONS });
  const line = (id, paint, layout = {}) => map.addLayer({ id, type: 'line', source: 'tracks', filter: NONE, layout: { 'line-cap': 'butt', 'line-join': 'round', ...layout }, paint });
  line('diff-gain', { 'line-color': '#12894e', 'line-opacity': 0.28, 'line-width': W(7) }, { 'line-cap': 'round' });
  line('diff-shift', { 'line-color': '#e0a100', 'line-opacity': 0.3, 'line-width': W(7) }, { 'line-cap': 'round' });
  line('diff-loss-bg', { 'line-color': '#c42b2b', 'line-opacity': 0.14, 'line-width': W(7) }, { 'line-cap': 'round' });
  line('diff-loss', { 'line-color': '#c42b2b', 'line-width': W(1), 'line-dasharray': [2.2, 1.6] });
  line('trk-constr', { 'line-color': '#5a666d', 'line-width': W(0.9), 'line-dasharray': [0.4, 2] }, { 'line-cap': 'round' });
  line('trk-nonrev', { 'line-color': '#8d979c', 'line-width': W(0.75) });
  line('trk-casing', { 'line-color': '#f2f4f3', 'line-width': W(2.1), 'line-opacity': 0.9 });
  line('trk-0', { 'line-color': '#444', 'line-width': W(1) });
  for (let n = 2; n <= MAXN; n++) for (let j = 1; j < n; j++)
    line(`trk-${n}-${j}`, { 'line-color': '#444', 'line-width': W(1), 'line-dasharray': [(n - j) * 3, j * 3] });
  line('trk-hit', { 'line-color': '#000', 'line-opacity': 0, 'line-width': 14 });

  const sfilter = NONE;
  map.addLayer({ id: 'sta-lost', type: 'circle', source: 'stations', filter: sfilter, minzoom: 10,
    paint: { 'circle-radius': ['interpolate', ['linear'], ['zoom'], 10, 2.5, 14, 5, 17, 8], 'circle-color': 'rgba(0,0,0,0)', 'circle-stroke-color': '#c42b2b', 'circle-stroke-width': 1.6 } });
  map.addLayer({ id: 'sta-gain', type: 'circle', source: 'stations', filter: sfilter, minzoom: 10,
    paint: { 'circle-radius': ['interpolate', ['linear'], ['zoom'], 10, 5, 14, 9, 17, 14], 'circle-color': '#12894e', 'circle-opacity': 0.3 } });
  map.addLayer({ id: 'sta-shut', type: 'circle', source: 'stations', filter: sfilter, minzoom: 11.5,
    paint: { 'circle-radius': ['interpolate', ['linear'], ['zoom'], 11.5, 1.6, 16, 4], 'circle-color': '#f2f4f3', 'circle-stroke-color': '#9aa5ab', 'circle-stroke-width': 1 } });
  map.addLayer({ id: 'sta', type: 'circle', source: 'stations', filter: sfilter, minzoom: 10.5,
    paint: { 'circle-radius': ['interpolate', ['linear'], ['zoom'], 10.5, 1.4, 13, 2.8, 16, 5, 18, 8], 'circle-color': '#fbfcfb', 'circle-stroke-color': '#16232b', 'circle-stroke-width': ['interpolate', ['linear'], ['zoom'], 10.5, 0.8, 14, 1.4, 17, 2] } });
  const label = (id, color, minzoom) => map.addLayer({ id, type: 'symbol', source: 'stations', filter: sfilter, minzoom,
    layout: { 'text-field': ['get', 'name'], 'text-font': ['Noto Sans Bold'], 'text-size': ['interpolate', ['linear'], ['zoom'], 12, 10, 16, 13.5],
      'text-variable-anchor': ['left', 'right', 'top', 'bottom'], 'text-radial-offset': 0.7, 'text-justify': 'auto', 'text-max-width': 9, 'text-padding': 3 },
    paint: { 'text-color': color, 'text-halo-color': '#f7f9f8', 'text-halo-width': 1.6 } });
  label('sta-label', '#16232b', 12.3);
  label('sta-lost-label', '#c42b2b', 12.3);
}

// ---------- render for a date ----------
// Photo overlay menu: sources nearest the timeline year come first ("Off" stays on top, the selection is kept).
let overlayYear = null;
const overlayYearOf = o => parseInt(o.name, 10) || new Date().getUTCFullYear();
function sortOverlays() {
  const sel = $('overlay-src'), y = new Date(S.day * DAY).getUTCFullYear();
  if (!sel || sel.options.length < 2 || y === overlayYear || document.activeElement === sel) return;
  overlayYear = y;
  const cur = sel.value, rank = new Map(OVERLAYS.map(o => [o.id, Math.abs(overlayYearOf(o) - y)]));
  [...sel.options].filter(o => o.value).sort((a, b) => rank.get(a.value) - rank.get(b.value)).forEach(o => sel.add(o));
  sel.value = cur;
}

function render(force) {
  const day = S.day, prev = S.mode === 'compare' ? S.prev : null;
  drawDate(); drawRuler();
  sortOverlays();
  // signature of everything that affects the map: index of last change day <= day (and for prev)
  const idx = d => { let lo = 0, hi = changeDays.length; while (lo < hi) { const m = (lo + hi) >> 1; if (changeDays[m] <= d) lo = m + 1; else hi = m; } return lo; };
  const sig = idx(day) + '/' + (prev === null ? '-' : idx(prev)) + '/' + S.mode;
  if (sig === lastSig && !force) return;
  lastSig = sig;
  if (!map || !map.getLayer('trk-0')) return;

  const slot = Array.from({ length: MAXN }, () => new Map()); // slot j: color -> [k]
  const byN = Array.from({ length: MAXN + 1 }, () => []);
  const nonrev = [], constr = [], closed = [], inService = [];
  const gain = [], loss = [], shift = [];
  let trackLen = 0; const routesSeen = new Map();
  for (const key of keys) {
    const st = keyState(key, day);
    const st0 = prev === null ? undefined : keyState(key, prev);
    if (st) {
      if (st.s === 'nonrev') nonrev.push(key.k);
      else if (st.s === 'construction') constr.push(key.k);
      else {
        const cols = colorsOf(st.r).slice(0, MAXN); if (!cols.length) cols.push('#444');
        byN[cols.length].push(key.k);
        cols.forEach((c, j) => { if (!slot[j].has(c)) slot[j].set(c, []); slot[j].get(c).push(key.k); });
        if (st.s === 'closed') closed.push(key.k); else { inService.push(key.k); trackLen += key.len; }
        if (st.s === 'service') for (const r of st.r) routesSeen.set(r, (routesSeen.get(r) || 0) + key.main);
      }
    }
    if (st0 !== undefined) {
      const a = st0 && st0.s === 'service', b = st && st.s === 'service';
      if (!a && b) gain.push(key.k);
      else if (a && !b) loss.push(key.k);
      else if (a && b && realShift(st0.r, st.r, Math.min(prev, day))) shift.push(key.k);
    }
  }
  const inK = list => list.length ? ['in', ['get', 'k'], ['literal', list]] : NONE;
  const colorExpr = m => { if (!m.size) return '#444'; const e = ['match', ['get', 'k']]; for (const [c, ks] of m) e.push(ks, c); e.push('#444'); return e; };
  const drawn = [...inService, ...closed];
  map.setFilter('trk-casing', inK(drawn));
  map.setFilter('trk-0', inK(drawn));
  map.setPaintProperty('trk-0', 'line-color', colorExpr(slot[0]));
  map.setPaintProperty('trk-0', 'line-opacity', closed.length ? ['match', ['get', 'k'], closed, 0.3, 1] : 1);
  for (let n = 2; n <= MAXN; n++) for (let j = 1; j < n; j++) {
    const id = `trk-${n}-${j}`;
    map.setFilter(id, inK(byN[n]));
    if (byN[n].length) { map.setPaintProperty(id, 'line-color', colorExpr(slot[j])); map.setPaintProperty(id, 'line-opacity', closed.length ? ['match', ['get', 'k'], closed, 0.3, 1] : 1); }
  }
  map.setFilter('trk-nonrev', inK(nonrev));
  map.setFilter('trk-constr', inK(constr));
  map.setFilter('trk-hit', inK([...drawn, ...nonrev, ...constr, ...loss]));
  map.setFilter('diff-gain', inK(gain));
  map.setFilter('diff-shift', inK(shift));
  map.setFilter('diff-loss', inK(loss.filter(k => !nonrev.includes(k))));
  map.setFilter('diff-loss-bg', inK(loss));

  const live = new Set(Object.values(segs).filter(s => { const p = periodAt(s, day); return p && p.s === 'service'; }).map(s => s.id));
  const liveSta = stationList.filter(s => s.segList.some(x => live.has(x))).map(s => s.id);
  const byDate = [['<=', ['get', 'vf'], day], ['>', ['get', 'vt'], day]];   // the point to draw on this day (inside the open period o..c)
  const open = ['all', ...byDate, ['in', ['get', 'id'], ['literal', liveSta]]];
  map.setFilter('sta', open); map.setFilter('sta-label', open);
  map.setFilter('sta-shut', ['all', ...byDate, ['!', ['in', ['get', 'id'], ['literal', liveSta]]]]);
  if (prev !== null) {
    const [a, b] = prev < day ? [prev, day] : [day, prev];
    // opened in (a,b] and still open at day; closed in (a,b] and not open at day
    const fwd = prev < day;
    const g = fwd ? ['all', ['>', ['get', 'o'], a], ['<=', ['get', 'o'], b], ['>', ['get', 'c'], b]] : ['all', ['<=', ['get', 'o'], a], ['>', ['get', 'c'], a], ['<=', ['get', 'c'], b]];
    const l = fwd ? ['all', ['<=', ['get', 'o'], a], ['>', ['get', 'c'], a], ['<=', ['get', 'c'], b]] : ['all', ['>', ['get', 'o'], a], ['<=', ['get', 'o'], b], ['>', ['get', 'c'], b]];
    // of a station's several points, show the one drawn on this day; for one closed by now, its last (or first) point
    const here = ['all', ['<=', ['get', 'vf'], day], ['>', ['get', 'vt'], day]];
    const edge = fwd ? ['==', ['get', 'vt'], ['get', 'c']] : ['==', ['get', 'vf'], ['get', 'o']];
    map.setFilter('sta-gain', ['all', g, here]); map.setFilter('sta-lost', ['all', l, edge]); map.setFilter('sta-lost-label', ['all', l, edge]);
  } else { map.setFilter('sta-gain', NONE); map.setFilter('sta-lost', NONE); map.setFilter('sta-lost-label', NONE); }

  // title block
  const liveSet = new Set(liveSta);
  const nOpen = stationList.filter(s => liveSet.has(s.id) && s.periods.some(([o, c]) => o <= day && day < c)).length;
  $('stat-track').textContent = trackLen ? miles(trackLen).toFixed(1) + ' mi' : '0';
  $('stat-stations').textContent = nOpen;
  const era = [...(H.eras || [])].reverse().find(e => toDay(e.f) <= day);
  $('era').textContent = era ? era.label : 'Before the first line opened';
  const leg = [...routesSeen.entries()].sort((a, b) => (H.routes[a[0]].order ?? 99) - (H.routes[b[0]].order ?? 99) || b[1] - a[1]);
  $('legend').innerHTML = leg.map(([r]) => `<li><i style="background:${H.routes[r].color}"></i>${esc(H.routes[r].name)}</li>`).join('')
    + (nonrev.length ? '<li class="nonrev"><i></i>Track with no passenger service</li>' : '')
    + (closed.length ? '<li><i style="background:#999;opacity:.45"></i>Closed for rebuilding</li>' : '')
    + (constr.length ? '<li class="constr"><i></i>Under construction</li>' : '');
  drawLedger();
  writeHash();
}

// ---------- ledger: what changed between S.prev and S.day ----------
const TYPE_WORD = { works: 'Works',  open: 'Opened', close: 'Closed', reopen: 'Reopened', temp_close: 'Closed for rebuilding', temp_reopen: 'Reopened', nonrevenue: 'Passenger service ended', demolished: 'Demolished', realign: 'Realigned', tracks: 'Track change', construction_start: 'Construction began', service: 'Route change', note: 'Note' };
const TYPE_KIND = { open: 'gain', reopen: 'gain', temp_reopen: 'gain', close: 'loss', temp_close: 'loss', nonrevenue: 'loss', demolished: 'loss', realign: 'shift', tracks: 'shift', service: 'shift', construction_start: 'note', note: 'note' };
const MARK = { gain: '+', loss: '−', shift: '↔', note: '' };

function drawLedger() {
  const el = $('ledger');
  if (S.mode !== 'compare' || S.prev === null) { el.hidden = true; return; }
  el.hidden = false;
  const a = Math.min(S.prev, S.day), b = Math.max(S.prev, S.day), back = S.day < S.prev;
  $('ledger-title').textContent = `${fmtShort(a)} to ${fmtShort(b)}`;
  // net track change
  let gainLen = 0, lossLen = 0, shiftLen = 0;
  for (const key of keys) {
    const x = keyState(key, a), y = keyState(key, b);
    const xa = x && x.s === 'service', yb = y && y.s === 'service';
    if (!xa && yb) gainLen += key.len; else if (xa && !yb) lossLen += key.len; else if (xa && yb && realShift(x.r, y.r, a)) shiftLen += key.len;
  }
  const items = [], minor = [];
  const MAJOR = new Set(['open', 'close', 'reopen', 'temp_close', 'temp_reopen', 'nonrevenue', 'demolished', 'construction_start']);
  for (const s of Object.values(segs)) for (const e of s.events) if (e.day > a && e.day <= b) {
    if (e.layout && layouts.has(e.layout)) { items.push({ day: e.day, kind: 'shift', what: `${TYPE_WORD.realign}: ${s.name}`, why: e.text, src: e.src, p: e.p, segs: layouts.get(e.layout).segs }); continue; }
    (MAJOR.has(e.type) ? items : minor).push({ day: e.day, kind: TYPE_KIND[e.type] || 'note', what: e.type === 'note' ? s.name : `${TYPE_WORD[e.type] || e.type}: ${s.name}`, why: e.text, src: e.src, p: e.p, seg: s.id });
  }
  // operator and route changes on track that stayed in service, grouped
  const names = r => [...new Set(Object.values(r).flat())].map(id => H.routes[id]?.name || id).sort().join(', ');
  const swaps = new Map();
  for (const s of Object.values(segs)) for (let i = 1; i < s.periods.length; i++) {
    const p = s.periods[i], q = s.periods[i - 1];
    if (p.f > a && p.f <= b && q.t === p.f && p.s === 'service' && q.s === 'service') {
      const from = names(q.r), to = names(p.r); if (from === to || !realShift(Object.values(q.r).flat(), Object.values(p.r).flat(), q.f)) continue;
      const k = p.f + '|' + from + '|' + to; if (!swaps.has(k)) swaps.set(k, { day: p.f, from, to, segs: [] }); swaps.get(k).segs.push(s);
    }
  }
  for (const w of swaps.values()) items.push({ day: w.day, kind: 'shift', what: `${w.from} became ${w.to}`, why: w.segs.length === 1 ? w.segs[0].name : `${w.segs.length} sections of track, ${miles(w.segs.reduce((t, s) => t + s.len, 0)).toFixed(1)} mi`, segs: w.segs.map(s => s.id) });
  for (const e of H.eras || []) { const d = toDay(e.f); if (d > a && d <= b && d > toDay(H.meta.start)) items.push({ day: d, kind: 'note', what: e.label, why: e.note || '' }); }
  const stOpen = new Map(), stClose = new Map();
  for (const s of stationList) for (const [o, c] of s.periods) {
    if (o > a && o <= b) { if (!stOpen.has(o)) stOpen.set(o, []); stOpen.get(o).push(s); }
    if (c > a && c <= b) { if (!stClose.has(c)) stClose.set(c, []); stClose.get(c).push(s); }
  }
  let nSO = 0, nSC = 0;
  for (const [d, list] of stOpen) { nSO += list.length; items.push({ day: d, kind: 'gain', what: list.length === 1 ? `Station opened: ${list[0].name}` : `${list.length} stations opened`, stations: list }); }
  for (const [d, list] of stClose) { nSC += list.length; items.push({ day: d, kind: 'loss', what: list.length === 1 ? `Station closed: ${list[0].name}` : `${list.length} stations closed`, stations: list }); }
  const order = (x, y) => (x.day - y.day) * (back ? -1 : 1) || (x.stations ? 1 : 0) - (y.stations ? 1 : 0);
  items.sort(order); minor.sort(order);
  const sum = [];
  if (gainLen) sum.push(`<span class="gain"><b>+${miles(gainLen).toFixed(1)} mi</b> of track in service</span>`);
  if (lossLen) sum.push(`<span class="loss"><b>−${miles(lossLen).toFixed(1)} mi</b> out of service</span>`);
  if (shiftLen) sum.push(`<span class="shift"><b>${miles(shiftLen).toFixed(1)} mi</b> changed route</span>`);
  if (nSO) sum.push(`<span class="gain"><b>+${nSO}</b> station${nSO > 1 ? 's' : ''}</span>`);
  if (nSC) sum.push(`<span class="loss"><b>−${nSC}</b> station${nSC > 1 ? 's' : ''}</span>`);
  $('ledger-sum').innerHTML = sum.join('') || 'Nothing changed between these dates.';
  const ol = $('ledger-list');
  const row = (it, i, set) => `<li class="k-${it.kind}" data-i="${i}" data-set="${set}" tabindex="0"><span class="mark">${MARK[it.kind]}</span><div>
      <time>${fmt(it.day, it.p)}</time><div class="what">${esc(it.what)}</div>
      ${it.why ? `<div class="why">${esc(it.why)}</div>` : ''}
      ${it.stations && it.stations.length > 1 ? `<div class="stations-run">${it.stations.map(s => esc(s.name)).join(', ')}</div>` : ''}
      ${srcLinks(it.src || (it.stations && it.stations.length === 1 ? stationSrc(it.stations[0]) : null))}</div></li>`;
  ol.innerHTML = (items.length ? items.map((it, i) => row(it, i, 'a')).join('')
    : `<li class="empty">No openings, closures or route changes fall in this span. Try a longer step, or step by "each change".</li>`)
    + (minor.length ? `<li class="more"><details><summary>${minor.length} other dated note${minor.length > 1 ? 's' : ''}: track work, realignments, yards</summary><ol>${minor.map((it, i) => row(it, i, 'b')).join('')}</ol></details></li>` : '');
  ol.onclick = ol.onkeydown = ev => {
    if (ev.type === 'keydown' && ev.key !== 'Enter') return;
    if (ev.target.closest('a, summary')) return;
    const li = ev.target.closest('li[data-i]'); if (!li) return;
    const it = (li.dataset.set === 'a' ? items : minor)[+li.dataset.i];
    if (it.segs) flyToSegs(it.segs); else if (it.seg) flyToSegs([it.seg]); else if (it.stations) flyToPts(it.stations.map(s => [s.lon, s.lat]));
  };
  ol.scrollTop = 0;
}
const host = u => { try { return new URL(u).hostname.replace(/^www\./, '').replace(/^en\.wikipedia\.org$/, 'Wikipedia'); } catch { return 'source'; } };
const srcLinks = src => src && src.length ? `<div class="src">Source: ${src.map(u => `<a href="${esc(u)}" target="_blank" rel="noopener">${esc(host(u))}</a>`).join(', ')}</div>` : '';
const stationSrc = s => [s.cl, s.wiki].filter(Boolean);

function flyToSegs(ids) {
  const want = new Set(ids), b = new maplibregl.LngLatBounds();
  for (const f of TRACKS.features) if (want.has(f.properties.seg)) for (const c of f.geometry.coordinates) b.extend(c);
  if (!b.isEmpty()) map.fitBounds(b, { padding: pad(), maxZoom: 15.5, duration: 900 });
}
function flyToPts(pts) { const b = new maplibregl.LngLatBounds(); pts.forEach(p => b.extend(p)); map.fitBounds(b, { padding: pad(), maxZoom: 15, duration: 900 }); }
const pad = () => innerWidth < 760 ? 40 : { top: 60, bottom: 60, left: 300, right: S.mode === 'compare' ? 380 : 60 };

// ---------- inspector ----------
function inspectSeg(id) {
  const s = segs[id], day = S.day, p = periodAt(s, day);
  const now = !p ? 'Not standing on this date.' : p.s === 'service' ? `In passenger service: ${[...new Set(Object.values(p.r).flat())].map(r => esc(H.routes[r]?.name || r)).join(', ')}.`
    : p.s === 'nonrev' ? 'Track in place, no passenger service.' : p.s === 'closed' ? 'Closed for rebuilding.' : 'Under construction.';
  // a switch of track layout backed by another section's event is listed here too
  const lays = (s.layout || []).map(l => layouts.get(l.id)).filter(l => l && l.ev);
  const evs = [...s.events, ...lays.filter(l => l.owner !== s).map(l => l.ev)].sort((x, y) => x.day - y.day);
  $('inspect-body').innerHTML = `<h2>${esc(s.name)}</h2>${s.desc ? `<p class="sub">${esc(s.desc)}</p>` : ''}${s.where ? `<p class="sub">${esc(s.where)}</p>` : ''}
    <p class="now"><b>${fmt(day)}.</b> ${now}</p>
    <ol>${evs.map(e => `<li class="${e.day > day ? 'future' : ''}"><time>${fmt(e.day, e.p)}</time>${e.layout ? TYPE_WORD.realign + '. ' : e.type === 'note' ? '' : esc(TYPE_WORD[e.type] || '') + '. '}${esc(e.text || '')}${srcLinks(e.src)}</li>`).join('')}</ol>
    ${lays.map(l => `<p class="approx">${esc(l.place)}, ${l.text ? esc(l.text) : `the map draws the tracks before ${fmt(l.day)} as OpenStreetMap showed them on ${fmt(l.snap)}; from that date, as they are today.`}</p>`).join('')}
    ${s.approx ? `<p class="approx">${esc(s.approx)}</p>` : ''}`;
  $('inspect').hidden = false;
}
function inspectStation(id) {
  const s = stationList.find(x => x.id === id); if (!s) return;
  const rows = [];
  s.periods.forEach(([o, c], i) => { rows.push([o, i ? 'Reopened' : 'Opened', i ? s.po?.[i] : s.po?.[0]]); if (c < FOREVER) rows.push([c, 'Closed', null]); });
  $('inspect-body').innerHTML = `<h2>${esc(s.name)}</h2><p class="sub">${esc(s.line || '')}${s.aka ? ` (also known as ${esc(s.aka)})` : ''}</p>
    <ol>${rows.map(([d, w]) => `<li class="${d > S.day ? 'future' : ''}"><time>${fmt(d)}</time>${w}</li>`).join('')}</ol>
    ${s.note ? `<p class="approx">${esc(s.note)}</p>` : ''}${srcLinks(stationSrc(s))}`;
  $('inspect').hidden = false;
}

// ---------- date readout + ruler ----------
function drawDate() {
  const d = new Date(S.day * DAY);
  $('date-day').textContent = d.getUTCDate(); $('date-month').textContent = MONTHS[d.getUTCMonth()]; $('date-year').textContent = d.getUTCFullYear();
  $('date-dow').textContent = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'][d.getUTCDay()];
}
const ruler = $('ruler'); const rctx = ruler.getContext('2d');
let RW = 0, RH = 0; const RPAD = 22;
const x2day = x => Math.round(T0 + (x - RPAD) / (RW - 2 * RPAD) * (T1 - T0));
const day2x = d => RPAD + (d - T0) / (T1 - T0) * (RW - 2 * RPAD);
function sizeRuler() { const r = ruler.getBoundingClientRect(), dpr = devicePixelRatio || 1; RW = r.width; RH = r.height; ruler.width = RW * dpr; ruler.height = RH * dpr; rctx.setTransform(dpr, 0, 0, dpr, 0, 0); drawRuler(); }
function drawRuler() {
  if (!RW || !H) return;
  const c = rctx; c.clearRect(0, 0, RW, RH);
  const base = Math.round(RH * 0.56) + 0.5;
  // event marks: openings rise above the rule, closures hang below it
  const binW = 3, bins = new Map();
  for (const e of allEvents) { const b = Math.floor(day2x(e.day) / binW); const o = bins.get(b) || [0, 0]; o[e.sign > 0 ? 0 : 1] += e.w; bins.set(b, o); }
  const hOf = w => Math.min(base - 6, 3 + Math.sqrt(miles(w)) * 5.2);
  for (const [b, [g, l]] of bins) {
    if (g) { c.fillStyle = '#12894e'; const h = hOf(g); c.fillRect(b * binW, base - 1 - h, binW - 1, h); }
    if (l) { c.fillStyle = '#c42b2b'; const h = Math.min(RH - base - 16, 3 + Math.sqrt(miles(l)) * 5.2); c.fillRect(b * binW, base + 1, binW - 1, h); }
  }
  // compare span
  if (S.mode === 'compare' && S.prev !== null) { const xa = day2x(Math.min(S.prev, S.day)), xb = day2x(Math.max(S.prev, S.day)); c.fillStyle = 'rgba(22,35,43,0.09)'; c.fillRect(xa, 2, xb - xa, RH - 4); }
  // rule + ticks
  c.strokeStyle = '#16232b'; c.fillStyle = '#16232b'; c.lineWidth = 1;
  c.beginPath(); c.moveTo(RPAD, base); c.lineTo(RW - RPAD, base); c.stroke();
  c.font = `600 11px Archivo, sans-serif`; c.textAlign = 'center'; c.textBaseline = 'bottom';
  const y0 = new Date(T0 * DAY).getUTCFullYear() + 1, y1 = new Date(T1 * DAY).getUTCFullYear();
  const pxPerYear = (RW - 2 * RPAD) / ((T1 - T0) / 365.25);
  for (let y = y0; y <= y1; y++) {
    const x = Math.round(day2x(toDay(y + '-01-01'))) + 0.5;
    const dec = y % 10 === 0, five = y % 5 === 0;
    if (!dec && pxPerYear < 4 && !five) continue;
    c.globalAlpha = dec ? 1 : 0.45; c.beginPath(); c.moveTo(x, base); c.lineTo(x, base + (dec ? 9 : five ? 6 : 3.5)); c.stroke();
    if (dec && (pxPerYear * 10 > 44 || y % 20 === 0)) { c.globalAlpha = 1; c.fillText(y, x, RH - 2); }
  }
  c.globalAlpha = 1;
  // cursors
  if (S.mode === 'compare' && S.prev !== null) {   // the other end of the span: a hollow marker, so the two ends can be told apart
    const x = Math.round(day2x(S.prev)) + 0.5; c.strokeStyle = '#16232b'; c.lineWidth = 1.5; c.beginPath(); c.moveTo(x, 8); c.lineTo(x, RH - 16); c.stroke();
    c.fillStyle = '#fff'; c.beginPath(); c.moveTo(x - 6, 0.75); c.lineTo(x + 6, 0.75); c.lineTo(x, 8); c.closePath(); c.fill(); c.stroke(); c.fillStyle = '#16232b';
  }
  const x = Math.round(day2x(S.day)) + 0.5;
  c.strokeStyle = '#16232b'; c.lineWidth = 2; c.beginPath(); c.moveTo(x, 0); c.lineTo(x, RH - 16); c.stroke();
  c.beginPath(); c.moveTo(x - 6, 0); c.lineTo(x + 6, 0); c.lineTo(x, 8); c.closePath(); c.fill();
  ruler.setAttribute('aria-valuenow', new Date(S.day * DAY).getUTCFullYear()); ruler.setAttribute('aria-valuetext', fmt(S.day));
}

// ---------- moving through time ----------
const clamp = d => Math.max(T0, Math.min(T1, d));
function goto(day, { keepPrev = false } = {}) {
  day = clamp(day); if (day === S.day) return;
  if (!keepPrev) S.prev = S.day;
  S.day = day; schedule();
}
let raf = 0; function schedule() { if (!raf) raf = requestAnimationFrame(() => { raf = 0; render(); }); }
// the date one step from `day` (undefined when there is nowhere further to go)
function stepFrom(day, dir) {
  if (S.step === 'change') return dir > 0 ? changeDays.find(d => d > day) : [...changeDays].reverse().find(d => d < day);
  const n = parseInt(S.step), unit = S.step.slice(-1);
  const nd = clamp(addMonths(day, dir * n * (unit === 'y' ? 12 : 1)));
  return nd === day ? undefined : nd;
}
function stepBy(dir) { const nd = stepFrom(S.day, dir); if (nd !== undefined) goto(nd); }
// Compare needs a span: without one, it starts as one step back from the date shown
function defaultSpan() { if (S.prev === null || S.prev === S.day) S.prev = stepFrom(S.day, -1) ?? stepFrom(S.day, 1) ?? null; }
function setMode(m) {
  S.mode = m; $('mode-browse').setAttribute('aria-pressed', m === 'browse'); $('mode-compare').setAttribute('aria-pressed', m === 'compare');
  if (m === 'compare') defaultSpan();
  lastSig = ''; schedule();
}
let playTimer = 0;
function setPlay(on) {
  S.playing = on; $('play').textContent = on ? 'Pause' : 'Play'; $('play').setAttribute('aria-pressed', on);
  clearInterval(playTimer);
  if (!on) return;
  if (S.day >= T1) S.day = T0;
  if (S.mode === 'compare') playTimer = setInterval(() => { if (S.day >= T1) return setPlay(false); stepBy(1); }, 2600);
  else playTimer = setInterval(() => { if (S.day >= T1) return setPlay(false); goto(S.day + 61, { keepPrev: true }); }, 40);
}

function bindUI() {
  let dragging = false;
  const fromEvent = e => x2day(e.clientX - ruler.getBoundingClientRect().left);
  // Browse: the cursor follows the pointer. Compare: press where the span starts, hold, and let go where it ends.
  // Pressing on either end of the span moves that end alone; a click without a drag moves the nearer end.
  const GRAB = 8, CLICK = 4;
  let drag = null;   // { end: 'day' | 'prev', x0, moved, was: [prev, day] | null }
  const localX = e => e.clientX - ruler.getBoundingClientRect().left;
  const put = (end, d) => { d = clamp(d); if (S[end] === d) return; S[end] = d; schedule(); };
  ruler.addEventListener('pointerdown', e => {
    ruler.setPointerCapture(e.pointerId); setPlay(false);
    const x = localX(e);
    if (S.mode !== 'compare') { drag = { end: 'day', x0: x, moved: true, was: null }; return put('day', x2day(x)); }
    const dDay = Math.abs(x - day2x(S.day)), dPrev = S.prev === null ? Infinity : Math.abs(x - day2x(S.prev));
    if (Math.min(dDay, dPrev) <= GRAB) { drag = { end: dDay <= dPrev ? 'day' : 'prev', x0: x, moved: true, was: null }; return; }
    drag = { end: 'day', x0: x, moved: false, was: [S.prev, S.day] };
  });
  ruler.addEventListener('pointermove', e => {
    if (!drag) return;
    const x = localX(e);
    if (!drag.moved) { if (Math.abs(x - drag.x0) < CLICK) return; drag.moved = true; S.prev = clamp(x2day(drag.x0)); }
    put(drag.end, x2day(x));
  });
  const release = e => {
    if (!drag) return;
    if (e.type === 'pointerup' && !drag.moved) {
      const d = clamp(x2day(drag.x0)), [p, q] = drag.was;
      put(p !== null && Math.abs(d - p) < Math.abs(d - q) ? 'prev' : 'day', d);
    }
    drag = null; writeHash();
  };
  ruler.addEventListener('pointerup', release); ruler.addEventListener('pointercancel', release);
  // scrolling over the timeline moves through time
  let wheelAcc = 0, wheelLock = 0;
  $('deck').addEventListener('wheel', e => {
    e.preventDefault(); setPlay(false);
    const delta = Math.abs(e.deltaX) > Math.abs(e.deltaY) ? e.deltaX : e.deltaY;
    if (S.mode === 'compare') {
      wheelAcc += delta; const now = performance.now();
      if (Math.abs(wheelAcc) > 60 && now > wheelLock) { stepBy(Math.sign(wheelAcc)); wheelAcc = 0; wheelLock = now + 260; }
    } else goto(S.day + Math.round(delta * (e.shiftKey ? 0.05 : e.altKey ? 4 : 0.6)) || Math.sign(delta), { keepPrev: true });
  }, { passive: false });
  addEventListener('keydown', e => {
    if (e.target.matches('input, select, textarea') || $('about').open) return;
    if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
      const dir = e.key === 'ArrowRight' ? 1 : -1; e.preventDefault(); setPlay(false);
      if (S.mode === 'compare') stepBy(dir); else goto(e.shiftKey ? addMonths(S.day, dir * 12) : e.altKey ? S.day + dir : addMonths(S.day, dir), { keepPrev: true });
    } else if (e.key === ' ' && e.target === document.body) { e.preventDefault(); setPlay(!S.playing); }
    else if (e.key === 'Escape') $('inspect').hidden = true;
  });
  $('step-back').onclick = () => { setPlay(false); if (S.mode !== 'compare') setMode('compare'); stepBy(-1); };
  $('step-fwd').onclick = () => { setPlay(false); if (S.mode !== 'compare') setMode('compare'); stepBy(1); };
  $('step-size').onchange = e => { S.step = e.target.value; writeHash(); };
  $('mode-browse').onclick = () => setMode('browse');
  $('mode-compare').onclick = () => setMode('compare');
  $('play').onclick = () => setPlay(!S.playing);
  $('date').onclick = () => { const i = $('date-input'); i.max = toISO(T1); i.value = toISO(S.day); $('date').hidden = true; i.hidden = false; i.focus(); };
  const closeInput = commit => { const i = $('date-input'); if (commit && i.value) goto(toDay(i.value)); i.hidden = true; $('date').hidden = false; };
  $('date-input').onchange = () => closeInput(true); $('date-input').onblur = () => closeInput(false);
  $('date-input').onkeydown = e => { if (e.key === 'Enter') closeInput(true); if (e.key === 'Escape') closeInput(false); };
  $('inspect-close').onclick = () => { $('inspect').hidden = true; };
  const sel = $('overlay-src');
  for (const o of OVERLAYS) sel.add(new Option(o.name, o.id));
  sortOverlays();
  const applyOverlay = () => {
    const on = sel.value; $('overlay-opacity').hidden = !on;
    for (const o of OVERLAYS) { map.setLayoutProperty('ov-' + o.id, 'visibility', o.id === on ? 'visible' : 'none'); map.setPaintProperty('ov-' + o.id, 'raster-opacity', $('overlay-opacity').value / 100); }
    for (const l of ['rd-minor', 'rd-major', 'rd-mway', 'rail-other', 'park']) map.setLayoutProperty(l, 'visibility', on ? 'none' : 'visible');
  };
  sel.onchange = applyOverlay; $('overlay-opacity').oninput = applyOverlay;
  $('about-open').onclick = () => $('about').showModal(); $('about-close').onclick = () => $('about').close();
  addEventListener('resize', sizeRuler);
}

// ---------- URL ----------
let hashTimer = 0;
function writeHash() { clearTimeout(hashTimer); hashTimer = setTimeout(() => { const c = map.getCenter(); history.replaceState(null, '', `#d=${toISO(S.day)}&m=${S.mode}&s=${S.step}${S.mode === 'compare' && S.prev !== null ? '&from=' + toISO(S.prev) : ''}&v=${map.getZoom().toFixed(2)}/${c.lat.toFixed(4)}/${c.lng.toFixed(4)}`); }, 250); }
function readHash() {
  const q = new URLSearchParams(location.hash.slice(1)), out = {};
  if (/^\d{4}-\d\d-\d\d$/.test(q.get('d') || '')) out.day = toDay(q.get('d'));
  if (/^\d{4}-\d\d-\d\d$/.test(q.get('from') || '')) out.prev = toDay(q.get('from'));
  if (['browse', 'compare'].includes(q.get('m'))) out.mode = q.get('m');
  if (q.get('s')) out.step = q.get('s');
  const v = (q.get('v') || '').split('/').map(Number); if (v.length === 3 && v.every(isFinite)) out.view = v;
  return out;
}

// ---------- boot ----------
async function boot() {
  // 'no-cache': the browser asks the server whether its copy is still current, so a rebuilt map is never shown from an old copy
  const get = u => fetch(u, { cache: 'no-cache' }).then(r => { if (!r.ok) throw new Error(`${u}: ${r.status}`); return r.json(); });
  try { [H, TRACKS, STATIONS] = await Promise.all([get('data/history.json'), get('data/tracks.geojson'), get('data/stations.geojson')]); }
  catch (e) { $('era').textContent = 'The map data could not be loaded. Reload the page to try again.'; console.error(e); return; }
  prepare();
  const h = readHash();
  if (h.day !== undefined) S.day = clamp(h.day); if (h.prev !== undefined) S.prev = clamp(h.prev);
  if (h.mode) S.mode = h.mode; if (h.step && [...$('step-size').options].some(o => o.value === h.step)) S.step = h.step;
  if (S.mode === 'compare') defaultSpan();
  $('step-size').value = S.step; $('mode-browse').setAttribute('aria-pressed', S.mode === 'browse'); $('mode-compare').setAttribute('aria-pressed', S.mode === 'compare');
  $('about-body').innerHTML = H.about || '';
  map = new maplibregl.Map({ container: 'map', style: baseStyle(), center: h.view ? [h.view[2], h.view[1]] : [-87.69, 41.885], zoom: h.view ? h.view[0] : 10.4, minZoom: 8.5, maxZoom: 19, maxBounds: [[-89.2, 41.0], [-86.4, 42.8]], attributionControl: { compact: true }, dragRotate: false, pitchWithRotate: false });
  map.touchZoomRotate.disableRotation();
  map.addControl(new maplibregl.NavigationControl({ showCompass: false }), 'bottom-right');
  map.addControl(new maplibregl.ScaleControl({ unit: 'imperial' }), 'bottom-right');
  window._map = map; window._S = S;
  bindUI(); sizeRuler(); drawDate();
  map.on('load', () => {
    addLayers(); render(true);
    map.on('click', e => {
      const box = [[e.point.x - 5, e.point.y - 5], [e.point.x + 5, e.point.y + 5]];
      const st = map.queryRenderedFeatures(box, { layers: ['sta', 'sta-lost'] })[0];
      if (st) return inspectStation(st.properties.id);
      const tr = map.queryRenderedFeatures(box, { layers: ['trk-hit'] })[0];
      if (tr) return inspectSeg(tr.properties.seg);
      $('inspect').hidden = true;
    });
    for (const l of ['sta', 'trk-hit']) { map.on('mouseenter', l, () => map.getCanvas().style.cursor = 'pointer'); map.on('mouseleave', l, () => map.getCanvas().style.cursor = ''); }
    map.on('moveend', writeHash);
  });
  if (document.fonts) document.fonts.ready.then(drawRuler);
}
boot();
})();
