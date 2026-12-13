"""Render the lower-bound figure from the exported rational lower bounds."""
from pathlib import Path
import csv
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import NullLocator
base=Path(__file__).resolve().parent
with (base.parent/"results"/"slack.csv").open("r",encoding="utf8",newline="") as f:
    rows=np.array(list(csv.reader(f))[1:],dtype=float)
t=np.r_[rows[:,0],rows[-1,1]]
values=rows[:,2]
assert len(values)==122 and np.all(rows[1:,0]==rows[:-1,1])
assert (values>0).all() and t[-1]==19
i=values.argmin()
assert t[i]==.35 and t[i+1]==.375
mpl.rcParams.update({"font.family":"DejaVu Serif", "mathtext.fontset":"stix",
    "pdf.fonttype":42,"ps.fonttype":42,"font.size":11.3,
    "axes.linewidth":.6, "xtick.major.width":.6, "ytick.major.width":.6,
    "axes.spines.top":False,"axes.spines.right":False,"axes.titlepad":8,
    "axes.edgecolor":"#647581","xtick.color":"#2f414f","ytick.color":"#2f414f",
    "axes.labelcolor":"#1f3441","text.color":"#152f3f","axes.axisbelow":True})
navy="#0d5279"
accent="#a6411d"
fig,(a,b)=plt.subplots(1,2,figsize=(6.38,3.03),gridspec_kw={"width_ratios":[1.18,1]})
fig.subplots_adjust(left=.137,right=.977,bottom=.224,top=.85,wspace=.49)
for ax in (a,b):
    ax.grid(axis="y",color="#dce5eb",lw=.55)
    ax.set_xlabel(r"Log residual time $\tau$",labelpad=3)
    ax.tick_params(which="major",length=3,pad=3,labelsize=11.2)
a.set_title("(a)  All finite intervals",loc="left",fontsize=11.5)
a.set_yscale("log")
a.axvspan(17,19,color="#f4e8df",lw=0,zorder=-1)
a.axvline(17,color=accent,lw=.8,ls="--")
a.stairs(values,t,baseline=None,color=navy,lw=1.45)
a.annotate("Switch at 17",xy=(17,1.5e-2),xytext=(2.6,1.5e-2),ha="left",va="center",
   fontsize=11.15,color=accent,arrowprops={"arrowstyle":"->","lw":.8,"color":accent})
a.set(xlim=(0,19),ylim=(1.5e-7,.16),xticks=[0,4,8,12,16,19],yticks=10.**np.arange(-6,0))
a.yaxis.set_minor_locator(NullLocator())
a.set_ylabel("Slack lower bound",labelpad=3)
b.set_title(r"(b)  First unit of time",loc="left",fontsize=11.5)
b.stairs(values*1e6,t,baseline=None,color=navy,lw=1.35)
b.set(xlim=(0,1),ylim=(.36,.46),xticks=[0,.25,.5,.75,1],yticks=[.36,.39,.42,.45])
b.set_xticklabels(["0",".25",".50",".75","1"])
b.set_ylabel(r"Lower bound $\times\,10^6$",labelpad=3)
b.scatter((t[i]+t[i+1])/2,values[i]*1e6,s=21,color=accent,zorder=4,edgecolor="white",lw=.5)
b.annotate(r"$[0.350,\,0.375]$",xy=(.3625,.36964317),xytext=(.44,.431),fontsize=11.5,
           ha="center",color=accent,arrowprops={"arrowstyle":"->","lw":.85,"color":accent,"shrinkB":4})
fig.savefig(base/"slack.pdf",metadata={"Title":"Lower bounds on the normalized slack","CreationDate":None})
fig.savefig(base/"slack.png",dpi=300)
