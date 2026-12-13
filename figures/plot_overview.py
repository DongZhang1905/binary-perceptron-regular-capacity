"""Reproduce Figure 1 of The Regular Algorithmic Capacity of the Binary Perceptron.
Run with python -B plot_overview.py. Only Matplotlib is required.
The main axis is linear. The lower interval uses its own enlarged linear scale.
"""
from pathlib import Path
from decimal import Decimal
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, PathPatch
from matplotlib.path import Path as MPath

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
W, H = 459.36, 306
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
def elbow(x,y,mid,dest,xx,c):
    sign=1 if dest>y else -1
    seq=[(x,y),(mid-5,y),(mid,y),(mid,y+sign*5),(mid,dest-sign*5),
         (mid,dest),(mid+5,dest)]
    p=MPath(seq,[1,2,3,3,2,3,3])
    ax.add_patch(PathPatch(p,fill=False,ec=c,lw=1.05))
    arrow(mid+5,dest,xx,dest,c)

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
# Panel (b). Both arguments start at zero expected deficit.
heading(175,'(b)','Proof strategy')
stroke(123,176,457,176,rule,.57)
rect(1,214.5,106,62,'#f1f5f7',ec='#becfd8',rad=4)
txt(54,230,'Projection laws',9.55,ink,bold=True)
txt(54,244,'of HSS',9.55,ink,bold=True)
txt(54,261,r'Deficit $d(a)$',9.4,gray)
for cy,c,fill,sect,step,detail,result,content in [
    (216,navy,pale,'Sections 3–4','Gaussian repair','Rotate, correct and round','Regular capacity',
     r'$\alpha_{\rm reg}=\sup\{a:d(a)=0\}$'),
    (276,teal,aqua,'Sections 5–7','Variance budgets','A single split at $Q$','Deterministic search',
     'AMP, LP and spectral rounding')]:
    elbow(107,245.5,120,cy,134,c)
    txt(207,cy-15,sect,8.8,c,sans=True)
    txt(207,cy,step,9.85,ink,bold=True)
    txt(207,cy+14,detail,9.35,gray)
    arrow(279,cy,295,cy,c)
    rect(300,cy-25,158,50,fill,rad=4)
    if c==navy:
        txt(379,cy-8,result,10.1,c,bold=True)
        txt(379,cy+9,content,11.5,ink)
    else:
        txt(379,cy-13,result,10.1,c,bold=True)
        txt(379,cy+1,content,9.1,ink)
        txt(379,cy+13,'on the same matrix',9.1,ink)
fig.savefig(out/'overview.pdf',metadata={'Title':'Capacity at zero margin and proof strategy',
    'Creator':'Matplotlib','CreationDate':None,'ModDate':None})
fig.savefig(out/'overview.png',dpi=300)
plt.close(fig)
