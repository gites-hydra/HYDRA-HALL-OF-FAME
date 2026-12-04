
"""Generate the paper's matching vector PDF and SVG figures."""
import argparse
import html
import json
import math
from pathlib import Path

import pymupdf as pdf
from geometry_data import HERE, angle, cross, dot, unit

INK = "#162532"
SUB = "#435261"
GRID = "#dce4e9"
PAPER = "#ffffff"
COLORS = {"F":"#0072b2", "E":"#b64e09", "C":"#00765a"}
FILLS = {"F":"#dceffa", "E":"#fff0d6", "C":"#d8f1e7"}
CUTS = ("#184e82", "#9d3e12", "#007354")
DASHES = (None, (5,3), (2,2))
W = 620

def rgb(code):
    return tuple(int(code[i:i+2],16)/255 for i in (1,3,5))

class Canvas:
    def __init__(self, height, desc, fonts):
        self.document = pdf.open()
        self.page = self.document.new_page(width=W, height=height)
        self.fonts = fonts
        self.metrics = [pdf.Font(fontfile=str(f)) for f in fonts]
        for i, f in enumerate(fonts):
            self.page.insert_font(fontname=f"LM{i}", fontfile=str(f))
        self.svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}pt" height="{height}pt" viewBox="0 0 {W} {height}" role="img"><title>{html.escape(desc)}</title>']

    def path(self, points, stroke=INK, width=1., fill=None, closed=False, dash=None):
        if not points:
            return
        shape = self.page.new_shape()
        shape.draw_polyline(points)
        shape.finish(width=width, color=rgb(stroke) if stroke else None, lineCap=1, lineJoin=1,
                     fill=rgb(fill) if fill else None, closePath=closed,
                     dashes=f"[{' '.join(map(str,dash))}] 0" if dash else None)
        shape.commit()
        path = "M" + " L".join(f"{x:.4f},{y:.4f}" for x,y in points) + (" Z" if closed else "")
        dash_svg = f' stroke-dasharray="{" ".join(map(str,dash))}"' if dash else ""
        self.svg.append(f'<path d="{path}" fill="{fill or "none"}" stroke="{stroke or "none"}" stroke-width="{width}" stroke-linecap="round" stroke-linejoin="round"{dash_svg}/>')

    def line(self, a, b, color=INK, width=1., dash=None):
        self.path([a,b], stroke=color, width=width, dash=dash)

    def circle(self, x, y, radius, stroke=INK, fill=PAPER, width=1.):
        self.page.draw_circle((x,y),radius,color=rgb(stroke),fill=rgb(fill),width=width)
        self.svg.append(f'<circle cx="{x:.4f}" cy="{y:.4f}" r="{radius:.4f}" fill="{fill}" stroke="{stroke}" stroke-width="{width}"/>')

    def box(self, x, y, w, h, fill=PAPER, stroke=GRID):
        self.path([(x,y),(x+w,y),(x+w,y+h),(x,y+h)],stroke,1,fill,True)

    def label(self, x, y, value, size=13, bold=False, color=INK, align="start"):
        i = int(bold)
        length = self.metrics[i].text_length(value, fontsize=size)
        offset = {"start": 0, "middle": length/2, "end": length}[align]
        self.page.insert_text((x-offset,y),value,fontname=f"LM{i}",fontsize=size,color=rgb(color))
        self.svg.append(f'<text x="{x:.4f}" y="{y:.4f}" fill="{color}" font-family="Noto Sans, Arial, sans-serif" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{align}">{html.escape(value)}</text>')

    def marker(self, xy, family):
        x,y = xy
        color = COLORS[family]
        if family == "F":
            self.circle(x,y,3.8,INK,color,.85)
        elif family == "E":
            self.path([(x-3.5,y-3.5),(x+3.5,y-3.5),(x+3.5,y+3.5),(x-3.5,y+3.5)], INK,.85,color,True)
        else:
            self.path([(x,y-4.8),(x+4.5,y+3.5),(x-4.5,y+3.5)],INK,.85,color,True)

    def save(self, target):
        self.document.subset_fonts(fallback=False)
        self.document.save(target.with_suffix(".pdf"), deflate=True, garbage=4, no_new_id=True)
        self.document.close()
        target.with_suffix(".svg").write_bytes(("\n".join(self.svg) + "\n</svg>\n").encode())

def arc(p, q):
    length = angle(p,q)
    steps = max(1, math.ceil(length/(math.pi/180)))
    return [unit(tuple((1-t)*a+t*b for a,b in zip(p,q))) for t in (i/steps for i in range(steps+1))]

def horizon(p,q,front):
    dp,dq = dot(p,front),dot(q,front)
    t = dp/(dp-dq)
    return unit(tuple((1-t)*a+t*b for a,b in zip(p,q)))

def clip_polygon(poly, front):
    output = []
    for p,q in zip(poly, poly[1:]+poly[:1]):
        p_visible,q_visible = dot(p,front) >= 0,dot(q,front) >= 0
        if p_visible:
            output.append(p)
        if p_visible != q_visible:
            output.append(horizon(p,q,front))
    return output

def panel_title(c, x,y, index,title):
    c.label(x,y,index,13,True,"#23617a")
    c.label(x+23,y,title,16,True)

def globe(c, data, front, cx, cy, r):
    right = unit(cross((0,0,1),front))
    up = cross(front,right)
    def project(p):
        return cx+r*dot(p,right),cy-r*dot(p,up)
    c.circle(cx,cy,r,GRID,"#f7fafb")
    for i,cell in data["cells"].items():
        poly = clip_polygon([data["vertices"][a] for a in cell["cycle"]],front)
        points = [project(x) for p,q in zip(poly,poly[1:]+poly[:1]) for x in arc(p,q)[:-1]]
        c.path(points,None,0,FILLS[i[0]],True)
    for wall in data["walls"]:
        p,q = (data["vertices"][v] for v in wall["endpoints"])
        if dot(p,front) < 0 and dot(q,front) < 0:
            continue
        if dot(p,front) < 0:
            p = horizon(p,q,front)
        if dot(q,front) < 0:
            q = horizon(p,q,front)
        c.path([project(x) for x in arc(p,q)],INK,1)
    c.page.draw_circle((cx,cy),r,color=rgb(INK),width=1.1)
    c.svg.append(f'<circle cx="{cx}" cy="{cy}" r="{r}" fill="none" stroke="{INK}" stroke-width="1.1"/>')
    for i,cell in data["cells"].items():
        if dot(cell["site"],front) >= 0:
            c.marker(project(cell["site"]),i[0])

def partition(data, fonts):
    c = Canvas(432,"The partition seen from opposite hemispheres and its three equal-scale gnomonic representatives.",fonts)
    panel_title(c,28,21,"A","Orthographic views")
    front = unit((1.37,-2.14,3.03))
    for cx,g,title in [(183,front,"View 1"),(437,tuple(-v for v in front),"Antipodal view")]:
        globe(c,data,g,cx,131,96)
        c.label(cx,244,title,12,True,SUB,"middle")
    c.line((28,259),(592,259),GRID)
    panel_title(c,28,282,"B","Representative cells in gnomonic charts")
    for x, (family,name) in zip((112,310,508),zip("FEC",("Face","Edge","Corner"))):
        c.marker((x-46,301),family)
        c.label(x-34,305,f"{family} · {name}",14,True)
        cell = data["cells"][data["representatives"][family]]
        y,s = 358,76
        chart = lambda p: (x+s*p[0],y-s*p[1])
        c.path(list(map(chart,cell["polygon"])),COLORS[family],1.3,FILLS[family],True)
        c.line((x-48,y),(x+47,y),SUB,.65)
        c.line((x,y+43),(x,y-42),SUB,.65)
        c.label(x+48,y+4,"X",10,False,SUB)
        c.label(x-15,y-36,"Y",10,False,SUB)
        idx = [cell["cycle"].index(a) for a in cell["diametral_pairs"][0]]
        endpoints = [chart(cell["polygon"][i]) for i in idx]
        c.line(*endpoints,INK,1.3,(4,2))
        for p in endpoints:
            c.circle(*p,2.1,INK,PAPER,.9)
        value = f" = {cell['diameter_rad']:.6f} rad"
        glyphs = [("d",12,0),(family,8,2.4),(value,12,0)]
        widths = [c.metrics[1].text_length(t,fontsize=s) for t,s,_ in glyphs]
        start = x - sum(widths)/2
        for (text,size,drop),width in zip(glyphs,widths):
            c.label(start,420+drop,text,size,True)
            start += width
    return c

def axes(c,x,y,w,h,xmax,ymax,xlabels,ylabels):
    plot = lambda x0,y0:(x+w*x0/xmax,y-h*y0/ymax)
    for val,label in ylabels:
        p = plot(0,val)
        c.line(p,plot(xmax,val),GRID,.8)
        c.label(x-7,p[1]+4,label,11,False,SUB,"end")
    c.line((x,y),(x+w,y),INK,.9)
    c.line((x,y),(x,y-h),INK,.9)
    for val,label in xlabels:
        p = plot(val,0)
        c.line(p,(p[0],y+4),INK,.9)
        c.label(p[0],y+18,label,11,False,SUB,"middle")
    return plot

def pencil(data,fonts):
    c = Canvas(260,"Three great-circle cuts of the northern octagon and their section lengths across the proof pencil.",fonts)
    panel_title(c,22,22,"A","Three sections in the F chart")
    panel_title(c,324,22,"B","Spherical section length")
    chart = lambda p:(151+158*p[0],122-158*p[1])
    cell = data["cells"][data["representatives"]["F"]]
    c.path(list(map(chart,cell["polygon"])),COLORS["F"],1.5,FILLS["F"],True)
    for p,q,axis in [((-0.51,0),(.51,0),"X"),((0,-.52),(0,.52),"Y")]:
        c.line(chart(p),chart(q),SUB,.7,(2,3))
        xp,yp=chart(q)
        c.label(xp+5,yp+4,axis,10,False,SUB)
    examples = data["pencil"]["examples"]
    for i, row in enumerate(examples):
        p,q = map(chart,row["points"])
        c.line(p,q,CUTS[i],2,DASHES[i])
        for x,y in (p,q):
            c.circle(x,y,2.4,CUTS[i],PAPER,.9)
        c.line((38,209+i*20),(59,209+i*20),CUTS[i],2,DASHES[i])
        c.label(68,213+i*20,f"{i+1}   t/H = {row['fraction']:.2f} · {row['length_rad']:.3f} rad",12)
    d=data["D_rad"]
    plot = axes(c,365,193,222,136,1,d,[(0,"0"),(.5,"0.5"),(1,"1")],
                [(0,"0"),(.4,"0.4"),(.8,"0.8"),(d,"D")])
    c.label(365,45,"Length (rad)",12,True,SUB)
    c.label(476,231,"Normalized offset t/H",12,False,SUB,"middle")
    c.path([plot(x,y) for x,y in data["pencil"]["series"]],INK,1.5)
    for i,row in enumerate(examples):
        x,y=plot(row["fraction"],row["length_rad"])
        c.circle(x,y,4.,CUTS[i],PAPER,1.8)
        c.label(x+8,y+(15 if i == 0 else -7),str(i+1),11,True,CUTS[i])
    return c

def kernel(data,fonts):
    c = Canvas(248,"Exact support and proven convex bounds. No interior collision probabilities are plotted.",fonts)
    d,m = data["D_rad"], data["initial_slope_per_rad"]
    panel_title(c,22,22,"A","Full angular domain")
    panel_title(c,330,22,"B","Bounds on the collision kernel")
    x0,w,y0 = 38,251,141
    at = lambda t: x0+w*t/math.pi
    c.box(at(0),92,at(d)-at(0),29,"#dceffa","#aac5d4")
    c.box(at(d),92,at(math.pi)-at(d),29,"#edf0f2","#c3cdd5")
    c.label((at(0)+at(d))/2,111,"P > 0",13,True,INK,"middle")
    c.label((at(d)+at(math.pi))/2,111,"P = 0",13,True,INK,"middle")
    c.line((x0,y0),(x0+w,y0),INK,1)
    for t,text in [(0,"0"),(d,"D"),(math.pi,"π")]:
        x=at(t)
        c.line((x,y0),(x,y0+5),INK,1)
        c.label(x,y0+20,text,12,True,INK,"middle")
    c.label((at(0)+at(math.pi))/2,184,"Separation θ (rad)",12,False,SUB,"middle")
    c.label(x0,218,f"D = {d:.6f} rad",13,True)
    total=1.18
    plot=axes(c,363,164,224,112,total,1,[(0,"0"),(d,"D")],[(0,"0"),(1,"1")])
    c.label(363,41,"P(θ)",13,True,SUB)
    c.path([plot(0,1),plot(d,0),plot(-1/m,0)],"#aac5d4",.7,"#def0f5",True)
    c.line(plot(0,1),plot(d,0),INK,1.2,(2,3))
    c.line(plot(0,1),plot(-1/m,0),COLORS["E"],1.55,(6,3))
    c.line(plot(d,0),plot(total,0),INK,3)
    for t,y in [(0,1),(d,0)]:
        c.circle(*plot(t,y),3.7,INK,INK,.7)
    c.label(475,200,"Separation θ (rad)",12,False,SUB,"middle")
    c.label(335,221,f"Tangent slope  {m:.6f} rad⁻¹",12,False,COLORS["E"])
    c.label(335,239,"Shading shows the proven bounds.",11,True,SUB)
    return c

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--font-dir",required=True,type=Path,help="Directory containing Noto Sans Regular and Bold TTFs")
    parser.add_argument("--output",type=Path,default=HERE.parent/"paper/figures")
    args = parser.parse_args()
    fonts = [args.font_dir / name for name in ("NotoSans-Regular.ttf","NotoSans-Bold.ttf")]
    args.output.mkdir(parents=True,exist_ok=True)
    data = json.loads((HERE/"geometry.json").read_bytes())
    for name,fn in [("partition",partition),("pencil",pencil),("kernel",kernel)]:
        fn(data,fonts).save(args.output/name)

if __name__ == "__main__":
    main()
