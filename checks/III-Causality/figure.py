#!/usr/bin/env python3
"""Redraw the two analytic examples of Paper III."""

from math import pi
import os
from pathlib import Path
import tempfile

from check import shell


def main():
    with tempfile.TemporaryDirectory() as cache:
        os.environ.setdefault("MPLCONFIGDIR", cache)
        os.environ.setdefault("SOURCE_DATE_EPOCH", "1798502400")
        import matplotlib
        matplotlib.use("pdf")
        import matplotlib.pyplot as plt
        from matplotlib.ticker import FixedLocator, NullLocator
        import numpy as np

        ink,sea,rust,grey = "#133449","#006862","#964326","#526777"
        plt.rcParams.update({
            "font.size": 8, "font.family":"DejaVu Sans",
            "pdf.fonttype":42, "mathtext.fontset":"dejavusans",
            "axes.titleweight":"bold", "axes.titlecolor":ink, "axes.titlesize":8,
            "axes.labelsize":8,"axes.labelcolor":ink,"axes.edgecolor":grey,
            "xtick.color":grey,"ytick.color":grey, "xtick.labelsize":7, "ytick.labelsize":7,
            "axes.spines.top":False, "axes.spines.right":False, "axes.linewidth":.6,
            "xtick.major.size":2.5,"ytick.major.size":2.5,
        })
        fig,(a,b)=plt.subplots(1,2,figsize=(6.1,2.38))
        fig.subplots_adjust(left=.085,right=.974,bottom=.22,top=.835,wspace=.31)
        for ax in (a,b):
            ax.grid(axis="y",color="#dfebef",lw=.7)
            ax.set_axisbelow(True)
        a.set_title("A   A passing wavefront", loc="left")
        u=np.linspace(-2.2,2.2,441)
        data=np.asarray([shell(t,.5,1.) for t in u])
        a.axvline(0,color=grey,ls=":",lw=.8)
        a.plot(u,data[:,1],lw=1.7,color=sea)
        a.plot(u,np.abs(data[:,0]),lw=1.7,color=rust)
        a.plot(0,.25,'o',color=sea,ms=3)
        a.plot(0,1/24,'o',color=rust,ms=3)
        a.text(-2.12,.36,"Minimum record\nnoise cost",color=sea,size=7)
        a.text(.36,.094,"Phase magnitude",color=rust,size=7)
        a.set_xlabel(r"Hold offset $(cT-D)/R$")
        a.set_ylabel("Scaled magnitude")
        a.set_xlim(-2.2,2.2)
        a.set_ylim(-.009,.533)
        a.set_xticks([-2,-1,0,1,2])
        a.set_yticks([0,.1,.2,.3,.4,.5])
        b.set_title("B   Beyond the static bound",loc="left")
        s=np.geomspace(3,120,601)
        b.set_xscale("log")
        b.set_yscale("log")
        b.set_xlim(3,120);b.set_ylim(.009,1.6)
        b.plot(s,4/(np.sqrt(s*s-4)*(1+np.sqrt(1-4/s**2))),lw=1.7,color=ink)
        b.axhline(1/(2*pi*pi),lw=1.55,color=rust)
        b.plot(s,3/5+1/s+18/(35*s*s),lw=1.6,color=sea)
        b.text(6,.94,"Axial displacement",color=sea,size=7)
        b.text(11,.25,"Static upper bound",color=ink,size=7)
        b.text(4,.026,"Radial front",color=rust,size=7)
        b.set_ylabel(r"Scaled overlap $s^2\kappa$")
        b.set_xlabel(r"Separation $s=D/R$")
        b.xaxis.set_major_locator(FixedLocator([3.5,10,20,40,100]))
        b.set_xticklabels(["3.5","10","20","40","100"])
        b.yaxis.set_major_locator(FixedLocator([.01,.03,.1,.3,1]))
        b.set_yticklabels(["0.01","0.03","0.1","0.3","1"])
        for axis in (b.xaxis,b.yaxis):axis.set_minor_locator(NullLocator())
        fig.savefig((Path(__file__).resolve().parents[2] / "paper/III-Causality/front.pdf"),
                    metadata={"Title":"Retarded phase, record noise and scaled overlap"})
        plt.close(fig)


if __name__=="__main__":
    main()
