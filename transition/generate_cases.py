"""Generate Lean integer equalities for weighted leaves, numbered from one in preorder."""
import argparse
from math import prod, factorial
from pathlib import Path
from verify_prices import COUNTS, replay, require

def dot(a,b):
    return '('+' + '.join(f'{x}*{y}' for x,y in zip(a,b) if x!=0)+')'
def minimum(xs):
    if len(xs)==1:return xs[0]
    return '(Nat.min '+xs[0]+' '+minimum(xs[1:])+')'

def emit(mode, record):
    index,gap,size,vertices,den,l,h,unit,w=record
    require(gap>0 and size==unit*sum(w),"invalid positive margin")
    out=f"\n-- Weighted leaf {index}, order denominator {unit}, input denominator {den}.\n"
    Z=[z for z,_,_ in COUNTS]
    F=[prod(factorial(i) for i in z) for z in Z]
    out+='\nnamespace '+mode+'\n'
    out+='def W := '+'+'.join(map(str,w))+'\n'
    out+='def entropyCost := '+dot(w,[f'(high {i})' for i in w])+'\n'
    out+='def base := '+dot(w,[f'(coeff {d})' for d in F])+'\n'
    for j in range(5):
        out+=f'def m{j} := '+dot([z[j] for z in Z],w)+'\n'
    out+='def vertex := '+minimum([dot(['m'+str(i) for i in range(5)],[f'(low {x})' for x in v]) for v in vertices])+'\n'
    out+=f'''def gap (n : Nat) :=
  W*low W*{unit} + n*(base+vertex) -
  (entropyCost*{unit} + n*(4*W*high {den}) + W*{unit}*top n {unit})

theorem margin : Nat.min (gap {l}) (gap {h}) = {gap} := by decide +kernel
#print axioms margin
end {mode}
'''

    return out

RANGES={"lower":(445000000,1362064664,36112), "window":(1362064664,1362064665,1228)}

def collect(mode,first,last):
    l,h,count=RANGES[mode]
    best=None
    rows=[]
    class Complete(Exception):
        pass
    def accept(index,*data):
        nonlocal best
        gap,size=data[:2]
        if first is None:
            if best is None or gap*best[2]<size*best[1]:
                best=(index,*data)
        elif first<=index<=last:
            rows.append((index,*data))
            if index==last:
                raise Complete
    try:
        replay(mode,l,h,accept)
    except Complete:
        pass
    if first is None:
        return [best]
    require(len(rows)==last-first+1,"incomplete range")
    return rows

def build(mode=None,first=None,last=None):
    template=Path(__file__).with_name("HardCases.lean").read_text(encoding="utf8")
    header=template.split("-- Weighted leaf",1)[0].rstrip()+"\n"
    if mode:
        require(1<=first<=last<=RANGES[mode][2],"invalid leaf range")
        body="".join(emit(mode.title()+str(row[0]),row) for row in collect(mode,first,last))
    else:
        body="".join(emit(name.title(),collect(name,None,None)[0]) for name in RANGES)
    return header+body+"end HardCases\n"

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--range",nargs=3,metavar=("TREE","FIRST","LAST"),help="lower or window, inclusive")
    parser.add_argument("--output",type=Path,help="new Lean file, otherwise compare both minima with HardCases.lean")
    args=parser.parse_args()
    if args.range:
        require(args.output and args.range[0] in RANGES,"a range needs --output and a valid tree")
        source=build(args.range[0],int(args.range[1]),int(args.range[2]))
    else:
        source=build()
    if args.output:
        with args.output.open("x",encoding="utf8",newline="\n") as target:
            target.write(source)
    else:
        require(source==Path(__file__).with_name("HardCases.lean").read_text(encoding="utf8"),"sample mismatch")
        print("PASS: both minimum-margin Lean tests regenerated from the partition files.")
