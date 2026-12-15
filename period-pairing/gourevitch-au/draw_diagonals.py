"""Redraw the optional vector figure using Python and ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

fonts = Path(reportlab.__file__).parent / "fonts"
for kind in ("Vera", "VeraBd", "VeraIt"):
    pdfmetrics.registerFont(TTFont(kind, str(fonts / (kind + ".ttf"))))

pdf = canvas.Canvas(str(Path(__file__).with_name("diagonals.pdf")),
                    pagesize=(440, 106), invariant=1)
pdf.setTitle("Two cuts of the index lattice")
pdf.setAuthor("Period pairing")
ink, sea, gold, mist = map(HexColor, ["#16384c", "#00645c", "#b26127", "#cbdad9"])
def label(x, y, s, size=9, col=ink, font="Vera"):
    pdf.setFillColor(col)
    pdf.setFont(font, size)
    pdf.drawString(x, y, s)

for d, x in [(0,16), (2,160)]:
    y = 15
    w = 13
    label(x+17,93,"Shift  d = "+str(d),10,ink,"VeraBd")
    pdf.setLineWidth(.5)
    pdf.setStrokeColor(mist)
    for i in range(8):
        pdf.line(x+w*i, y, x+w*i, y+w*5)
    for j in range(6):
        pdf.line(x, y+w*j, x+w*7, y+w*j)
    for j in range(6):
        for i in range(8):
            pdf.setFillColor(sea if i>j+d else ink)
            pdf.circle(x+i*w,y+j*w,2.35,fill=1,stroke=0)
    pdf.setStrokeColor(gold)
    pdf.setLineWidth(1.35)
    path = pdf.beginPath()
    path.moveTo(x+(d+.5)*w,y-.5*w)
    for j in range(6):
        path.lineTo(x+(j+d+.5)*w,y+(j+.5)*w)
        if j<5:
            path.lineTo(x+(j+d+1.5)*w,y+(j+.5)*w)
    pdf.drawPath(path)
    label(x-10,y+5*w-3,"j",10,ink,"VeraIt")
    label(x+7*w+6,y-3,"i",10,ink,"VeraIt")
    label(x-8,y-9,"0",8)
label(294,79,"Index sets in the proof",10,ink,"VeraBd")
for k,(col,txt) in enumerate([(ink,"Right half    i ≤ j + d"), (sea,"Left half      i > j + d"), (gold,"Surviving edges")]):
    if k<2:
        pdf.setFillColor(col)
        pdf.circle(297,60-18*k,2.7,fill=1,stroke=0)
    else:
        pdf.setStrokeColor(col)
        pdf.line(292,24,302,24)
    label(308,57-18*k,txt,10)
pdf.save()
