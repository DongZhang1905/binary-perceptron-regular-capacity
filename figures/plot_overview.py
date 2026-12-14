"""Reproduce Figure 1 of The Regular Algorithmic Capacity of the Binary Perceptron.
Run with python -B plot_overview.py. Only Matplotlib is required.
The main axis is linear. The lower interval uses its own enlarged linear scale.
"""
from pathlib import Path
from decimal import Decimal
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

out = Path(__file__).resolve().parent
mpl.rcParams.update({'font.family':'DejaVu Serif','mathtext.fontset':'stix',
    'pdf.fonttype':42,'ps.fonttype':42,'text.color':'#152f3f',
    'axes.linewidth':.6,'text.kerning_factor':0})
lo, hi = Decimal('0.7624006147'), Decimal('0.7624262932')
assert hi-lo == Decimal('0.0000256785')
# Theorem A.2 of Li, Schramm and Zhou, and Table 1 of Zhang and Li.
lsz, zl = .10, .60
# Jo and Lee, Theorems 1.1 and 1.2. This is an online guarantee.
online = .32747
# The static value is plotted to the precision of the displayed comparison.
star = .8330785995
W, H = 459.36, 346
fig = plt.figure(figsize=(W/72, H/72), facecolor='white')
ax = fig.add_axes((0,0,1,1), xlim=(0,W), ylim=(H,0))
ax.set_axis_off()
navy, red, teal = '#0d5279','#a34a26','#116663'
ink, gray, rule = '#152f3f', '#415e70', '#b1c4ce'
pale, aqua = '#ecf3f8','#e5f3ef'
def txt(x,y,label,size=10,color=ink,ha='center',bold=False,sans=False, **kwargs):
    return ax.text(x,y,label,ha=ha,va='center',fontsize=size,color=color,
        fontfamily='DejaVu Sans' if sans else 'DejaVu Serif',
        fontweight='bold' if bold else 'regular',zorder=6,**kwargs)
def stroke(x,y,xx,yy,c=rule,w=.85,ls='solid',level=2):
    return ax.plot([x,xx],[y,yy],lw=w,color=c,solid_capstyle='round',
                   linestyle=ls,zorder=level)[0]
def mark(x,y,shape,c,size,closed=True,w=1.15):
    ax.plot([x],[y],marker=shape,markersize=size,ls='none',
            markerfacecolor=c if closed else 'white',markeredgecolor=c,
            markeredgewidth=w,zorder=7)
def rect(x,y,width,height,fill,ec='none',rad=4,linewidth=.7):
    ax.add_patch(FancyBboxPatch((x,y),width,height,boxstyle=f'round,pad=0,rounding_size={rad}',
                                fc=fill,ec=ec,lw=linewidth,zorder=1))
def heading(y,tag,label):
    txt(1,y,tag,11.5,navy,'left',True)
    txt(25,y,label,11.5,ink,'left',True)
def arrow(x,y,xx,yy,c):
    ax.add_patch(FancyArrowPatch((x,y),(xx,yy),arrowstyle='-|>',lw=1.03,
                                 color=c,mutation_scale=9,shrinkA=0,shrinkB=0,zorder=4))

# Panel (a). Direct labels keep the empirical observation visually distinct.
heading(9,'(a)','Capacity at zero margin')
for x,shape,c,label,s,fill in [
        (208,'o',navy,'Proved',5,True),(277,'D',red,'Numerical',5.5,False),
        (365,'*',red,'Conjectured',9,False)]:
    mark(x,9,shape,c,s,fill,1.0)
    txt(x+9,9,label,9.15,gray,'left',sans=True)
def X(t):
    return 12+499*float(t)
y=58
xr,xs=X(lo),X(star)
stroke(X(0),y,439,y,gray,1.1)
arrow(438,y,444,y,gray)
txt(453,57.5,r'$\alpha$',11.8,ink)
for i in range(0,8):
    u=i/10
    stroke(X(u),y-2.8,X(u),y+3.2,gray,.8)
for i in (0,2,4):
    txt(X(i/10),y+12,f'{i/10:g}',9.2,gray)

for x,label,value,col,m in [(X(lsz),'LP + rounding','0.10',navy,'o'),
                             (X(online),'Online search','0.32747',navy,'o'),
                             (X(zl),'Iterated LPs','0.60',red,'D'),
                             (xr,'This paper',r'$\alpha_{\rm reg}\approx 0.7624$',teal,'o')]:
    txt(x,29,label,9.45,col,bold=True)
    txt(x,42,value,11.3 if m=='o' and x==xr else 10.5,col)
    stroke(x,49,x,55,col,.78)
    mark(x,y,m,col,6.1 if x!=xr else 7,m=='o')
mark(xs,y,'o',navy,6)
stroke(xs,61,xs,67,navy,.8)
txt(456,74,r'Storage $\alpha_{\star}\approx 0.83308$',10.0,navy,'right')
stroke(xr+4.5,y,xs-4,y,teal,2.3,(0,(1.1,1.3)),3)
# The unknown threshold lies in the interval. The star marks a conjecture, not a data point.
mark(14,90,'*',red,10.4,False,1.06)
txt(25,90,r'$\alpha_{\rm poly}=\alpha_{\rm reg}$',11.7,red,'left')
txt(346,90,r'Possible range of $\alpha_{\rm poly}$',10,ink,'right')
stroke(352,90,xr,90,gray,.78,(0,(2.2,2.2)))
stroke(xr,90,xs,90,gray,1)
for x in (xr,xs): stroke(x,86,x,94,gray,1)
# The two endpoints are the rigorous bounds; only the left one is included.
rect(1,104,W-2,52,aqua,rad=4)
txt(12,120,r'Regular capacity  $\alpha_{\rm reg}$',9.8,teal,'left',True)
txt(12,138,r'Width $2.56785\times10^{-5}$',10,ink,'left')
def Z(t):
    return 146 + 303*float((Decimal(t)-Decimal('.762397'))/Decimal('.000033'))
a,b=Z(lo),Z(hi)
stroke(148,125,445,125,'#8dbfb6',.85)
for i in range(4):
    x=Z(Decimal('.76240')+Decimal('.00001')*i)
    stroke(x,122,x,128,'#8dbfb6',.7)
stroke(a,125,b,125,teal,2.05)
mark(a,125,'o',teal,6.35)
mark(b,125,'o',teal,6.35,False,1.45)
txt((a+b)/2,115,'Enlarged interval',9,teal)
for x,q in [(a,lo),(b,hi)]:txt(x,141,str(q),10.2,ink)
# Panel (b). The side branches prove opposite inequalities.
heading(175,'(b)','Proof strategy')
stroke(123,176,457,176,rule,.57)
mid = W/2
rect(155,193,149,55,'#eff3f6',ec='#b3c7d3',rad=4)
txt(mid,208,'Remaining variance',10.1,ink,bold=True)
txt(mid,228,r'$\mathsf{R}(a)\quad\alpha_{\mathsf{R}}=\max\{a:\mathsf{R}(a)\}$',11.45,navy)
for x,head,line,eq,c,fill in [
    (66,'Attainability','Alternating products','Repair at smaller load',teal,aqua),
    (393,'Obstruction','Joint spectral bound','Gaussian concentration',navy,pale)]:
    rect(x-65,193,130,55,fill,rad=4)
    txt(x,206,head,10.0,c,bold=True)
    txt(x,221,line,9.22,ink)
    txt(x,235,eq,9.15,ink)
arrow(155,220,134,220,teal)
arrow(304,220,325,220,navy)
for x,x2,col in [(66,146,teal),(393,313,navy)]:
    stroke(x,248,x,269,col,.95)
    arrow(x,269,x2,269,col)
rect(150,255,159,28,'#163f56',rad=4)
txt(mid,269,r'$\alpha_{\rm reg}=\alpha_{\mathsf{R}}$',13.5,'white')
txt(105,258.5,r'$\alpha_{\rm reg}\geq\alpha_{\mathsf{R}}$',10.2,teal)
txt(354,258.5,r'$\alpha_{\rm reg}\leq\alpha_{\mathsf{R}}$',10.2,navy)
arrow(mid,283,mid,296,gray)
rect(155,299,149,44,'#eff3f6',ec='#b3c7d3',rad=4)
txt(mid,312,'Optimal split',10,ink,bold=True)
txt(mid,329,r'Switch at $Q$',10.5,gray)
arrow(155,321,134,321,teal)
arrow(304,321,325,321,navy)
for x,head,detail,c,fill in [
    (66,'Deterministic search','AMP, LP and rounding',teal,aqua),
    (393,'Numerical bounds','Construction and dual test',navy,pale)]:
    rect(x-65,299,130,44,fill,rad=4)
    txt(x,312,head,9.45,c,bold=True)
    txt(x,329,detail,8.93,ink)
fig.savefig(out/'overview.pdf',metadata={'Title':'Capacity at zero margin and proof strategy',
    'Creator':'Matplotlib','CreationDate':None,'ModDate':None})
fig.savefig(out/'overview.png',dpi=300)
plt.close(fig)
