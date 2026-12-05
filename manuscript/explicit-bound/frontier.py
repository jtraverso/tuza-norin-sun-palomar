"""Cota de orden máximo por caminos inducidos, paridad y número de componentes."""
from fractions import Fraction as F
from math import comb

def techo(a,b):
    return -((-a)//b)

def limite(n):
    q=comb(n,2);ext=n*(n+1)//4;m=0
    for t in range(n//3+1):
        u=n-3*t
        # b(J) >= 2r+1, y e-r <= ext-alpha.
        # En el complemento de los caminos el grafo es una unión de cliques.
        r0=(ext-2-2*t-max(1,techo(u+bool(u),2)))//3
        if r0<0:continue
        c=techo(u*u,6*r0+3*u) if u else 0
        r1=(ext-2-2*t-max(1,techo(u+c,2)))//3
        # Se pierden como máximo u aristas en el empaquetamiento cíclico,
        # y entre las parejas incidentes a los caminos faltan al menos t.
        if q//2+1-2*r1 <= u+q-comb(u,2)-t:
            m=max(m,r1)
    return F(m,n*n)

def maximo(a,b):
    return max((limite(n),n) for n in range(a,b+1))
if __name__=='__main__':
    import sys
    a,b=map(int,sys.argv[1:]);q,n=maximo(a,b);print('FRONTERA',a,b,q,'en',n)
