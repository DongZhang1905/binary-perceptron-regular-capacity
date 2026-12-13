"""Plot the two analytic bounds in the comparison theorem. No simulation."""
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
base=Path(__file__).resolve().parent
mpl.rcParams.update({"font.family":"DejaVu Serif","mathtext.fontset":"stix",
    "pdf.fonttype":42,"ps.fonttype":42,"font.size":11.3,
    "axes.linewidth":.6,"xtick.major.width":.6,"ytick.major.width":.6,
    "axes.spines.top":False,"axes.spines.right":False,"axes.titlepad":8,
    "axes.edgecolor":"#647581","xtick.color":"#2f414f","ytick.color":"#2f414f",
    "axes.labelcolor":"#1f3441","text.color":"#152f3f","axes.axisbelow":True})
navy,red,teal="#0d5279","#a34a26","#116663"
rho=1/(2*np.log(2.0))
eta=2/3
z=np.linspace(0,1,2001)
v=z**eta
u=z**rho
diff=v-u
point=.25**eta-np.exp(-1)
assert np.all(diff[1:-1]>0) and abs(diff[500]-point)<1e-12
fig,(a,b)=plt.subplots(ncols=2,figsize=(6.38,2.91))
fig.subplots_adjust(left=.077,right=.97,top=.84,bottom=.229,wspace=.34)
for ax in (a,b):
    ax.grid(axis="y",color="#dce5eb",lw=.55)
    ax.set_xlabel(r"Fraction left, $z$",labelpad=3)
    ax.tick_params(which="major",length=3,pad=3,labelsize=11.2)
    ax.set(xlim=(1,0),xticks=[1,.75,.5,.25,0],xticklabels=["1",".75",".5",".25","0"])
a.set_title("(a)  Row and column bounds",loc="left",fontsize=11.6)
a.set(ylim=(0,1.04),yticks=[0,.25,.5,.75,1],yticklabels=["0",".25",".5",".75","1"])
a.plot(z,v,color=red,lw=1.45,label=r"Row  $z^{2/3}$")
a.plot(z,u,color=navy,lw=1.25,ls=(0,(3.5,1.6)),label=r"Column  $z^{1/(2\log 2)}$")
a.legend(loc="lower left",frameon=False,fontsize=11.2,borderpad=.04,handlelength=1.35,handletextpad=.55)
b.set_title("(b)  Deficit bound",loc="left",fontsize=11.6)
b.fill_between(z,0,diff,color="#d7ede8",lw=0)
b.plot(z,diff,color=teal,lw=1.55)
b.vlines(.25,0,point,color=teal,lw=.75,ls="--")
b.scatter([.25],[point],s=18,color=teal,zorder=3)
b.set(ylim=(0,.0325),yticks=[0,.01,.02,.03])
b.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
b.annotate(r"$2^{-4/3}-e^{-1}$"+'\n'+r"$\approx 2.90\%$",(.25,point),xytext=(.49,.010),
    ha="center",va="center",fontsize=11.3,color=teal,
    arrowprops={"arrowstyle":"->","lw":.7,"color":teal,"shrinkB":4})
fig.savefig(base/"comparison.pdf",metadata={"Title":"Remaining weighted budgets at the static saddle","CreationDate":None,"ModDate":None})
