"""Replay each independent Lean source. Requires Python, Node, and check.mjs."""
from pathlib import Path
import argparse
import hashlib
import re
import subprocess
import sys
from math import comb

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "Shannon": {"Sidon.gu58_real"},
    "RenyiSidon": {"Sidon.tangent", "Sidon.renyi_sidon", "Sidon.fullSupport", "Sidon.cap"},
    "BinaryAll": {"Binary.biasStrict", "Binary.binaryClassification"},
    "Endpoints": {"Sidon.minEntropy_ge_three", "Sidon.minEntropy_binary",
                  "Sidon.minEntropy_sidon", "Sidon.sharp", "Sidon.fullSupport"},
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(p, msg):
    if not p:
        raise ValueError(msg)


def audit(name, log):
    found = set()
    for line in log.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line.strip())
        require(m, f"{name}: unexpected checker output: {line[:250]}")
        require(set(m[2].split(", ")) == AXIOMS, f"{name}: check dependencies for {m[1]}")
        require(m[1] not in found, f"{name}: duplicate entry")
        found.add(m[1])
    require(found == EXPECTED[name], f"{name}: theorem list differs: {found}")


def certificates(source):
    # Direct coefficient extraction with x = 1 + h*d, y = 1-d.
    # h = 1/2 (right) or -1 (left). The denominator is 8^k.
    specs = [(3,4,'L'),(4,5,'L'),(5,0,'L'),(3,4,'R'),(4,5,'R'),
             (5,6,'R'),(6,7,'R'),(7,9,'R'),(9,10,'R'),(10,12,'R'),(12,0,'R')]
    total = 0
    for k, ell, side in specs:
        tag = f"aux{k}_{ell}{side}"
        part = source.split("theorem " + tag + " ", 1)[1].split(":= by ring", 1)[0]
        body = part.split(" = ", 1)[1]
        d, y, H = ("(2*x-2)", "(3-2*x)", 1) if side == "R" else ("(1-x)", "x", -2)
        # 8*x*(3-x)/2 = 8 + 2*H*d - H^2*d^2. Here H = 2*h.
        coeff = [1]
        for _ in range(k):
            new = [0]*(len(coeff)+2)
            for i, v in enumerate(coeff):
                for j, c in enumerate([8, 2*H, -H**2]):
                    new[i+j] += c*v
            coeff = new
        if ell:
            for i in range(2, 2*k+1):
                coeff[i] = coeff[i]*2**ell + comb(2*k,i)*H**i*2**(3*k-i)
        # Subtract the tangent, then homogenize by powers of d+y.
        vals = [sum(coeff[i]*comb(2*k-i, j-i) for i in range(2,j+1))
                for j in range(2,2*k+1)]
        require(min(vals) >= 0 and vals[-1] > 0, f"{tag}: sign error")
        terms = [f"{v} * {d}^{j} * {y}^{2*k-2-j}" for j,v in enumerate(vals) if v]
        rhs = f"{d}^2 * (" + " + ".join(terms) + f") / {8**k}"
        require("".join(rhs.split()) == "".join(body.split()), f"{tag}: expansion mismatch")
        total += len(terms)
    print(f"Checked {len(specs)} exact polynomial identities ({total} nonzero terms).")


def files():
    rows = (HERE/"SHA256.txt").read_text(encoding="utf-8-sig").splitlines()
    want = {name+ext for name in EXPECTED for ext in (".lean", ".log")}
    want.update({"verify.py", "README_zh.md", "Proof_notes.md"})
    for row in rows:
        h, file = row.split("  ", 1)
        require(file in want, f"Unexpected or duplicate manifest entry: {file}")
        want.remove(file)
        require(hashlib.sha256((HERE/file).read_bytes()).hexdigest() == h, f"Hash mismatch: {file}")
    require(not want, f"Missing manifest entries: {want}")
    for name in EXPECTED:
        src = (HERE/(name+".lean")).read_text(encoding="utf-8-sig")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", src),
                f"{name}: review source")
        audit(name, (HERE/(name+".log")).read_text(encoding="utf-8-sig"))
        if name == "RenyiSidon":
            certificates(src)
    print("Manifest, source scan and saved dependency reports passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = None
    parser.add_argument("--checker", type=Path, default=default)
    parser.add_argument("--node", default="node")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--only", choices=EXPECTED)
    group.add_argument("--files-only", action="store_true", help="No new Lean checking")
    args = parser.parse_args()
    files()
    if args.files_only:
        print("Offline audit only. No Lean process launched.")
        return
    if args.checker is None:
        parser.error("Supply --checker PATH for a fresh Lean replay.")
    chk = args.checker.resolve()
    require(chk.is_file(), f"Missing {chk}. Set --checker PATH.")
    for name in ([args.only] if args.only else EXPECTED):
        print("Checking", name, flush=True)
        result = subprocess.run([args.node, str(chk), "--strict", name+".lean",
                                 "-D", "warningAsError=true"], cwd=HERE,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf-8", errors="replace")
        print(result.stdout, end="", flush=True)
        if result.returncode:
            sys.exit(result.returncode)
        audit(name, result.stdout)
    print("Fresh Lean replay passed for the selected files.")


if __name__ == "__main__":
    main()
