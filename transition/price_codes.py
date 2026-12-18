"""Witnesses for PriceBounds.checkAt. No numerical library is needed to verify the stored codes."""
import argparse
import base64
from collections import Counter
from math import comb, factorial, prod
from pathlib import Path
import re
import zlib
import verify_prices as v

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/"lean"/"counts"/"SidonEntropy.lean"
BOOK=HERE/"price_codes.txt"
TREES={"lower":(445000000,1362064664,36112,34425),"window":(1362064664,1362064665,1228,783)}
BITS=50
WIDTH=(70*BITS+7)//8
require=v.require

def addr(z):
    return comb(sum(z[1:])+3,4)+comb(sum(z[2:])+2,3)+comb(sum(z[3:])+1,2)+z[4]

ROWS=[(addr(z),z,v.low(625)-v.high(prod(factorial(k) for k in z))) for z,_,_ in v.COUNTS]
require([j for j,_,_ in ROWS]==list(range(70)),"address mismatch")

def create(target):
    """Only this optional step proposes weights using floating point."""
    blob=bytearray()
    def save(i,gap,size,M,D,l,h,t,weights):
        require(all(0<=w<1<<BITS for w in weights),"weight overflow")
        code=sum(w<<(BITS*j) for j,w in enumerate(weights))
        blob.extend(code.to_bytes(WIDTH,"little"))
    for name,(lo,hi,count,_) in TREES.items():
        v.replay(name,lo,hi,save)
    packed=base64.b64encode(zlib.compress(blob,6)).decode("ascii")
    with target.open("x",encoding="ascii",newline="\n") as f:
        for i in range(0,len(packed),120):
            print(packed[i:i+120],file=f)

def load(book=BOOK):
    data=zlib.decompress(base64.b64decode("".join(book.read_text("ascii").split()),validate=True))
    require(len(data)==sum(r[2] for r in TREES.values())*WIDTH,"book length")
    out={}
    start=0
    for name,(_,_,count,_) in TREES.items():
        out[name]=[int.from_bytes(data[k:k+WIDTH],"little") for k in range(start,start+WIDTH*count,WIDTH)]
        start+=WIDTH*count
    return out

def check(code,M,D,l,h,t):
    """Same two-sided integer comparison as paid, collecting the five first moments."""
    require(0<code<1<<(70*BITS) and D>0 and t>0 and min(map(min,M))>0,"invalid input")
    W=0
    cost=0
    base=0
    moments=[0]*5
    for j,z,c in ROWS:
        w=(code>>(BITS*j))% (1<<BITS)
        if w:
            W+=w
            cost+=w*v.high(w)
            base+=w*c
            for i in range(5):
                moments[i]+=w*z[i]
    require(W>0 and sum(moments)==4*W,"invalid weight vector")
    a=(W*v.low(W)-cost)*t
    b=base-4*W*v.high(D)
    slopes=[b+sum(m*v.low(x) for x,m in zip(row,moments)) for row in M]
    gap=min(a+n*slope-W*t*v.uniform(n,t) for n in (l,h) for slope in slopes)
    require(gap>0,"failed strict separation")
    return gap//(W*t)

def verify(name,codes,source):
    lo,hi,count,sample=TREES[name]
    stream=iter((HERE/("partition_"+name+".txt")).read_text("ascii").strip())
    index=0
    total=Counter()
    def walk(M,D,l,h,t):
        nonlocal index
        op=next(stream,None)
        require(op is not None,"short tree")
        total[op]+=1
        if op=="W":
            index+=1
            try:
                return check(codes[index-1],M,D,l,h,t)
            except ValueError as exc:
                raise ValueError(f"{name} leaf {index}: {exc}") from exc
        if op in "LB":
            return v.R
        if op=="A":
            return min(walk(M,D,2*l,l+h,2*t),walk(M,D,l+h,2*h,2*t))
        require(op in "0123456789","bad opcode")
        i,j=v.PAIRS[int(op)]
        def split(u,w):
            return tuple(tuple((M[u][a]+M[w][a] if k==u else 2*M[k][a]) for a in range(5)) for k in range(5))
        return min(walk(split(i,j),2*D,l,h,t),walk(split(j,i),2*D,l,h,t))
    bound=walk(v.ROOT,1920,lo,hi,10**8)
    require(next(stream,None) is None and index==len(codes)==count and bound>0,"incomplete replay")
    m=re.search(r"def "+name+r"Code : ℕ := (\d+)",source)
    require(m and int(m[1])==codes[sample-1],"Lean sample mismatch")
    print(f"PASS {name}, {sum(total.values())} nodes, {index} codes, {10*index} comparisons, minimum floor of scaled gap {bound}",flush=True)

def emit(name,first,last,path,codes,source):
    require(1<=first<=last<=len(codes),"range uses one-based weighted ranks")
    with path.open("x",encoding="utf8",newline="\n") as f:
        print(source.rstrip(),file=f)
        print("\nnamespace PriceBounds\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 12000",file=f)
        for i in range(first-1,last):
            print(f"theorem {name}Bill{i+1} : {name}At {i} {codes[i]} = true := by decide +kernel",file=f)
            print(f"#print axioms {name}Bill{i+1}",file=f)
        print("end PriceBounds",file=f)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group()
    group.add_argument("--create",type=Path,help="propose a fresh codebook at an unused path")
    group.add_argument("--emit",nargs=4,metavar=("TREE","FIRST","LAST","FILE"),help="append actual kernel tests to a copy of the count proof")
    args=p.parse_args()
    if args.create:
        create(args.create)
    else:
        codes=load()
        source=SOURCE.read_text(encoding="utf8")
        if args.emit:
            name,first,last,file=args.emit
            emit(name,int(first),int(last),Path(file),codes[name],source)
        else:
            for name,rows in codes.items():
                verify(name,rows,source)
            print("All packed integer tests passed externally. Lean is not invoked by this script.")
