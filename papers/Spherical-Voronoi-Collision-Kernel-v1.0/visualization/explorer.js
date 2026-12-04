
"use strict";

const get = id => document.getElementById(id);
const data = JSON.parse(get("geometry").textContent);
const palette = {
  F: {stroke: "#0072b2", fill: "#dceffa", name: "Face"},
  E: {stroke: "#b64e09", fill: "#fff0d6", name: "Edge"},
  C: {stroke: "#00765a", fill: "#d8f1e7", name: "Corner"},
};
const siteIds = Object.keys(data.cells).sort((a,b) => Number(a.slice(1))-Number(b.slice(1)));
const familyIds = ["F", "E", "C"];
const dot = (a,b) => a.reduce((total,x,i) => total+x*b[i],0);
const cross = (a,b) => [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const unit = a => { const length = Math.hypot(...a); return a.map(x => x/length); };
const blend = (a,b,t) => a.map((x,i) => (1-t)*x+t*b[i]);
const angle = (a,b) => Math.atan2(Math.hypot(...cross(a,b)),dot(a,b));
const radians = x => x*Math.PI/180;
const degrees = x => x*180/Math.PI;
const format = (x, digits=2) => (Math.abs(x)<.5*10**(-digits)?0:x).toFixed(digits);
const clamp = (x,a,b) => Math.max(a,Math.min(x,b));
const number = (id) => get(id).valueAsNumber;
const visible = family => get("show-"+family).checked;
const current = () => data.cells[get("cell").value];
const epsilon = 2e-12;

let yaw, pitch;
const sphere = get("sphere");
const chart = get("chart");
const sphereOrigin = [260,202];
const chartOrigin = [235,160];
const chartScale = 195;

function path(points, attributes, closed=false) {
  if (!points.length) return "";
  const d = "M"+points.map(p => p.map(x => format(x)).join(",")).join("L")+(closed?"Z":"");
  return '<path d="'+d+'" '+attributes+'/>';
}
function circle(point,r,attributes) {
  return '<circle cx="'+format(point[0])+'" cy="'+format(point[1])+'" r="'+r+'" '+attributes+'/>';
}
function label(point,text,attributes="") {
  return '<text x="'+format(point[0])+'" y="'+format(point[1])+'" '+attributes+'>'+text+'</text>';
}
function marker([x,y],family,selected) {
  let out = selected ? circle([x,y],8,'stroke="#152d3a" stroke-width="1.5" fill="#ffffff"') : "";
  const paint = 'fill="'+palette[family].stroke+'" stroke="#152d3a" stroke-width="1.05"';
  if (family === "F") out += circle([x,y],4.5,paint);
  if (family === "E") out += path([[x-4,y-4],[x+4,y-4],[x+4,y+4],[x-4,y+4]],paint,true);
  if (family === "C") out += path([[x,y-5.3],[x+5,y+4],[x-5,y+4]],paint,true);
  return out;
}
function clipEdge(p,q,front) {
  const a=dot(p,front), b=dot(q,front);
  if (a < 0 && b < 0) return null;
  if (a < 0) return [unit(blend(p,q,a/(a-b))),q];
  if (b < 0) return [p,unit(blend(p,q,a/(a-b)))];
  return [p,q];
}
function clipFace(poly,front) {
  const out=[];
  for (let i=0;i<poly.length;i++) {
    const p=poly[i], q=poly[(i+1)%poly.length];
    const a=dot(p,front), b=dot(q,front);
    if (a>=0) out.push(p);
    if ((a>=0)!==(b>=0)) out.push(unit(blend(p,q,a/(a-b))));
  }
  return out;
}
function arc(p,q) {
  const count=Math.max(1,Math.ceil(degrees(angle(p,q))*1.15));
  return Array.from({length:count+1},(_,i)=>unit(blend(p,q,i/count)));
}
function clipSection(polygon,azimuth,offset) {
  const n=[Math.cos(azimuth),Math.sin(azimuth)], v=[n[1],-n[0]];
  let lo=-Infinity, hi=Infinity;
  for (let i=0;i<polygon.length;i++) {
    const p=polygon[i], q=polygon[(i+1)%polygon.length];
    const g=[q[1]-p[1],p[0]-q[0]];
    const denom=dot(g,v), num=dot(g,p)-offset*dot(g,n);
    if (Math.abs(denom)<epsilon) {
      if (num < -epsilon) return null;
    } else if (denom>0) hi=Math.min(hi,num/denom);
    else lo=Math.max(lo,num/denom);
  }
  if (lo>hi+epsilon) return null;
  if (Math.abs(lo-hi)<epsilon) lo=hi=(lo+hi)/2;
  return [lo,hi].map(s=>n.map((b,j)=>offset*b+s*v[j]));
}
function lift([x,y],cell) {
  const [a,b]=cell.chart_axes;
  return unit(cell.site.map((u,j)=>u+x*a[j]+y*b[j]));
}

function renderSphere(cut) {
  const selected=get("cell").value;
  const front=[Math.cos(pitch)*Math.cos(yaw),Math.cos(pitch)*Math.sin(yaw),Math.sin(pitch)];
  const right=[-Math.sin(yaw),Math.cos(yaw),0];
  const up=cross(front,right);
  const radius=175*number("zoom");
  const project=p=>[sphereOrigin[0]+radius*dot(p,right),sphereOrigin[1]-radius*dot(p,up)];
  const outline=circle(sphereOrigin,radius,'fill="none" stroke="#304958" stroke-width="1.4"');
  let layers=circle(sphereOrigin,radius,'fill="#f9fcfd" stroke="none"');
  for (const [id,cell] of Object.entries(data.cells)) {
    if (!visible(id[0])) continue;
    const poly=clipFace(cell.cycle.map(v=>data.vertices[v]),front);
    if (poly.length<3) continue;
    const points=poly.flatMap((p,i)=>arc(p,poly[(i+1)%poly.length]).slice(0,-1).map(project));
    const fill=id===selected ? palette[id[0]].stroke+"4d" : palette[id[0]].fill;
    layers+=path(points,'data-family="'+id[0]+'" fill="'+fill+'" stroke="none"',true);
  }
  if (get("show-walls").checked) {
    for (const wall of data.walls) {
      if (!wall.cells.some(id=>visible(id[0]))) continue;
      const endpoints=clipEdge(...wall.endpoints.map(v=>data.vertices[v]),front);
      if (endpoints) layers+=path(arc(...endpoints).map(project),
                                'data-wall="" fill="none" stroke="#304958" stroke-width="1.25"');
    }
  }
  if (get("show-section").checked && visible(selected[0]) && cut) {
    const lifted=cut.map(p=>lift(p,current()));
    const endpoints=clipEdge(...lifted,front);
    if (endpoints) {
      const curve=arc(...endpoints).map(project);
      layers+=path(curve,'data-section="" fill="none" stroke="#ffffff" stroke-width="6" stroke-linecap="round"');
      layers+=path(curve,'fill="none" stroke="#952e72" stroke-width="3.6" stroke-linecap="round"');
      for (const p of lifted) {
        if (dot(p,front)>=0) layers+=circle(project(p),3.7,'fill="#ffffff" stroke="#952e72" stroke-width="2"');
      }
    }
  }
  layers+=outline;
  for (const id of siteIds) {
    const cell=data.cells[id];
    if (!visible(id[0]) || dot(cell.site,front)<0) continue;
    const p=project(cell.site);
    layers+=marker(p,id[0],id===selected);
    if (get("show-labels").checked) layers+=label([p[0]+7,p[1]-6],id,'class="site-id"');
  }
  sphere.innerHTML=layers;
}

function renderChart(cut,azimuth,offset) {
  const id=get("cell").value, cell=current();
  const colors=palette[id[0]];
  const project=p=>[chartOrigin[0]+chartScale*p[0],chartOrigin[1]-chartScale*p[1]];
  const axis='stroke="#667e8c" stroke-width="1" stroke-dasharray="3 4"';
  let content=path([[-.75,0],[.75,0]].map(project),axis);
  content+=path([[0,-.7],[0,.7]].map(project),axis);
  content+=label(project([.78,0]),"X",'class="site-id"');
  content+=label(project([.035,.7]),"Y",'class="site-id"');
  content+=path(cell.polygon.map(project),'fill="'+colors.fill+'" fill-opacity=".72" stroke="'+colors.stroke+'" stroke-width="2"',true);
  const line=[-2,2].map(s=>[offset*Math.cos(azimuth)+s*Math.sin(azimuth),offset*Math.sin(azimuth)-s*Math.cos(azimuth)]);
  content+=path(line.map(project),'stroke="#94427a" stroke-dasharray="5 6" stroke-width="1.4" fill="none"');
  content+=marker(chartOrigin,id[0],false);
  for (const p of cell.polygon) content+=circle(project(p),2.6,'fill="#152d3a"');
  if (cut) {
    content+=path(cut.map(project),'data-section="" stroke="#952e72" stroke-width="3.2" stroke-linecap="round" fill="none"');
    for (const p of cut) content+=circle(project(p),4.4,'fill="#ffffff" stroke="#952e72" stroke-width="2"');
  }
  chart.innerHTML=content;
}

function render() {
  const id=get("cell").value;
  const cell=current();
  const azimuth=radians(number("azimuth")), offset=number("offset");
  const cut=clipSection(cell.polygon,azimuth,offset);
  const length=cut ? angle(...cut.map(p=>lift(p,cell))) : 0;
  renderSphere(cut);
  renderChart(cut,azimuth,offset);
  get("zoom-value").value=format(number("zoom"),2)+"×";
  get("azimuth-value").value=format(number("azimuth"),1)+"°";
  get("offset-value").value=format(offset,3);
  get("chart-info").textContent=palette[id[0]].name+" "+id+" · "+cell.cycle.length+
    " sides · diameter "+format(cell.diameter_rad,6)+" rad ("+format(degrees(cell.diameter_rad))+"°)";
  const status=cut ? (length>epsilon?"Section arc":"Tangency at one point") : "Empty section";
  const result=status+" · "+format(length,6)+" rad · "+format(degrees(length),4)+"°";
  if (get("section-info").textContent!==result) get("section-info").textContent=result;
  get("endpoints").textContent=cut ?
    "Chart endpoints: "+(length>epsilon?cut:cut.slice(0,1)).map(p=>"("+p.map(x=>format(x,5)).join(", ")+")").join(" and ") : "";
}
function diameter() {
  const cell=current();
  const [a,b]=cell.diametral_pairs[0].map(v=>cell.polygon[cell.cycle.indexOf(v)]);
  const n=unit([a[1]-b[1],b[0]-a[0]]);
  get("azimuth").value=(degrees(Math.atan2(n[1],n[0]))+360)%360;
  get("offset").value=dot(n,a);
  render();
}
function resetCamera() {
  yaw=Math.atan2(-2.14,1.37);
  pitch=Math.atan2(3.03,Math.hypot(1.37,2.14));
  get("zoom").value=1;
}
function changeZoom(increment) {
  get("zoom").value=clamp(number("zoom")+increment,.65,1.85);
  render();
}

for (const family of familyIds) {
  const group=document.createElement("optgroup");
  group.label=palette[family].name;
  for (const id of siteIds.filter(s=>s[0]===family)) {
    const option=document.createElement("option");
    option.value=id;
    option.textContent=id+(data.representatives[family]===id?" · representative":"");
    group.append(option);
  }
  get("cell").append(group);
  const cell=data.cells[data.representatives[family]];
  const row=get("data-table").insertRow();
  for (const value of [family+" · "+palette[family].name,data.class_counts[family],cell.cycle.length,
                       format(cell.diameter_rad,6),format(cell.area_sr,6)]) row.insertCell().textContent=value;
}
get("sites-count").textContent=siteIds.length;
get("vertices-count").textContent=Object.keys(data.vertices).length;
get("walls-count").textContent=data.walls.length;
get("D-value").textContent=format(data.D_rad,6);
get("cell").value=data.representatives.F;
get("cell").addEventListener("change",()=>{get("show-"+get("cell").value[0]).checked=true;diameter();});
get("diameter-cut").addEventListener("click",diameter);
get("center-cut").addEventListener("click",()=>{get("offset").value=0;render();});
get("tangent-cut").addEventListener("click",()=>{
  const az=radians(number("azimuth"));
  const n=[Math.cos(az),Math.sin(az)];
  get("offset").value=Math.max(...current().polygon.map(p=>dot(p,n)));
  render();
});
get("reset-camera").addEventListener("click",()=>{ resetCamera();render(); });
for (const id of ["zoom","azimuth","offset","show-F","show-E","show-C","show-walls","show-labels","show-section"]) {
  get(id).addEventListener("input",render);
}
function rotate(dx,dy) {
  yaw=(yaw+dx)%(2*Math.PI);
  pitch=clamp(pitch+dy,-1.54,1.54);
  render();
}
let drag=null;
sphere.addEventListener("pointerdown",event=>{
  if (event.button!==0) return;
  drag={id:event.pointerId,x:event.clientX,y:event.clientY};
  sphere.setPointerCapture(event.pointerId);
});
sphere.addEventListener("pointermove",event=>{
  if (!drag || drag.id!==event.pointerId) return;
  rotate((event.clientX-drag.x)*.008,(event.clientY-drag.y)*.008);
  drag.x=event.clientX;drag.y=event.clientY;
});
for (const type of ["pointerup","pointercancel","lostpointercapture"]) {
  sphere.addEventListener(type,()=>{drag=null;});
}
sphere.addEventListener("keydown",event=>{
  const rotations={ArrowLeft:[-.10,0],ArrowRight:[.10,0],ArrowUp:[0,.10],ArrowDown:[0,-.10]};
  if (rotations[event.key]) rotate(...rotations[event.key]);
  else if (["+", "="].includes(event.key)) changeZoom(.1);
  else if (event.key==="-") changeZoom(-.1);
  else return;
  event.preventDefault();
});
resetCamera();
diameter();
