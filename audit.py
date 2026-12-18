"""Audit release hashes and saved Lean reports. Reconstruct both tree streams without invoking Lean or checking weights."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def require(ok, why):
    if not ok:
        raise ValueError(why)

def manifest(directory):
    files=set()
    for line in (directory/"SHA256.txt").read_text(encoding="utf-8-sig").splitlines():
        digest,name=line.split("  ",1)
        require(name not in files and (directory/name).resolve().is_relative_to(directory), name)
        files.add(name)
        data=(directory/name).read_bytes()
        require(hashlib.sha256(data).hexdigest()==digest, f"Hash mismatch: {name}")
    return files

def compare_plan(src,mode):
    """Recover every preorder symbol from Lean, including all shared subtrees."""
    tag="Replay."+mode.capitalize()
    body=src.split("namespace "+tag+"\n",1)[1].split("end "+tag+"\n",1)[0]
    words={ch:ch for ch in "WLB"}
    for line in body.splitlines():
        if not line.startswith("def "):
            continue
        m=re.fullmatch(r"def (p[0-9]+|root) : Plan := (.*)",line)
        require(m and m[1] not in words,"Malformed or repeated plan definition")
        tokens=iter(m[2].replace("("," ( ").replace(")"," ) ").split())
        def expand():
            token=next(tokens)
            if token=="(":
                w=expand()
                require(next(tokens)==")","Unmatched parenthesis")
                return w
            if token=="cut":
                code=next(tokens)
                require(re.fullmatch("time|d[0-9]",code),"Unknown cut")
                return ("A" if code=="time" else code[1])+expand()+expand()
            return words[token]
        words[m[1]]=expand()
        require(next(tokens,None) is None,"Trailing plan tokens")
    tree=(HERE/"transition"/("partition_"+mode+".txt")).read_text(encoding="ascii").strip()
    require(words["root"]==tree,mode+" preorder mismatch")
    print(f"PASS {mode} preorder: {len(tree)} nodes, {tree.count('W')} weighted leaves.")



def main():
    files=manifest(HERE)
    counts=HERE/"lean"/"counts"
    parts=manifest(counts)
    require(len(parts)==5 and "SidonEntropy.lean" in parts, "Count manifest")
    subprocess.run([sys.executable,"-B",str(HERE/"lean"/"two-input"/"verify.py"),"--files-only"],check=True)
    src=(counts/"SidonEntropy.lean").read_text(encoding="utf-8-sig")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",src),
            "Unexpected declaration, tactic or comment in count source")
    for mode in ("lower","window"):
        compare_plan(src,mode)
    reports=(counts/"SidonEntropy.log").read_text(encoding="utf-8-sig").splitlines()
    require(len(reports)==src.count("#print axioms")==176,"Wrong report count")
    arithmetic=HERE/"transition"/"PriceChecks.lean"
    text=arithmetic.read_text(encoding="utf-8-sig")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b",text),"Unexpected arithmetic source")
    result=arithmetic.with_suffix(".log").read_text(encoding="utf-8-sig").splitlines()
    require(text.count("#print axioms")==3 and result==[
        f"'PriceBounds.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in ("lower_log","upper_power","weightedTest")],"Arithmetic reports")
    sample=HERE/"transition"/"HardCases.lean"
    text=sample.read_text(encoding="utf-8-sig")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b",text),"Unexpected sample source")
    result=sample.with_suffix(".log").read_text(encoding="utf-8-sig").splitlines()
    require(text.count("#print axioms")==text.count("by decide +kernel")==2 and result==[
        f"'HardCases.{name}.margin' does not depend on any axioms"
        for name in ("Lower","Window")],"Sample reports")
    sys.path.insert(0,str(HERE/"transition"))
    sys.dont_write_bytecode=True
    import blocks
    block=HERE/"transition"/"Prefix.lean"
    require(block.read_text(encoding="utf8")==blocks.generate(src,blocks.p.load(),"both",1,32,True),"Compact proof mismatch")
    rows=block.with_suffix(".log").read_text(encoding="utf8").splitlines()
    keys=["Replay.Lower.shape","Replay.Window.shape","PriceBounds.block_sound","PriceBounds.join","PriceBounds.ofBlocks","PriceBounds.windowRange1To32","PriceBounds.lowerRange1To32","PriceBounds.reducePrefix"]
    require(rows==["'"+k+"' "+("does not depend on any axioms" if i in (0,1,3) else "depends on axioms: [propext, Classical.choice, Quot.sound]") for i,k in enumerate(keys)],"Block reports")
    names=set()
    for row in reports:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[propext(, Classical.choice, Quot.sound)?\]",row)
        if m is None:
            m=re.fullmatch(r"'(Replay\.(?:Lower|Window)\.shape)' does not depend on any axioms",row)
        require(m and m[1] not in names,row)
        names.add(m[1])
    expected={"Direct.bestOrbit","Direct.logPeakGap","Direct.orbitLocalization",
              "FourFive.uniformThroughFirstLoss","FourFive.firstLossBoundary","FourFive.pairSlopePositive",
              "FourFive.pairIsolation","FourFive.isolatedFair","FourFive.discontinuousLoss","FourFive.atLeastSix",
              "Direct.uniformNeighborhood","Window.commonWindow","Window.pairSign",
              "Cube.binomialSign","Cube.strictPair","Direct.tiltedCenter","Direct.thirdBits",
              "Direct.quantitativeInterior","Direct.collisionBits","Direct.collisionConvex",
              "Direct.collisionUnique","Direct.outcomeCard","Direct.finiteSameMeanWithZeros","Direct.finiteAttained","Direct.finiteBestFull",
              "Direct.allFiniteMaximizers","Direct.allMaximizers","Direct.uniqueDenominator",
              "FourFive.globalUpper","FourFive.gradientIntegers","FourFive.gapIntegers",
              "FourFive.crossingSeparation","FourFive.quadraticExclusion","Cell.localized"}
    expected.update(['High.rising', 'High.cone', 'High.localRegime', 'High.eventualOrbit', 'FourFive.residualBounds', 'FourFive.witnessLogGap', 'FourFive.neverOptimal', 'FourFive.strictlyEarlier', 'FourFive.gradientBound', 'FourFive.excludeAtLeft'])
    expected.update(['Expansion.uniqPhi', 'Expansion.inverseBound', 'Expansion.residual', 'Expansion.expansion', 'Example45.optimum', 'Example45.heavyExpansion'])
    expected.update(['Transition.cutoff', 'Transition.locate', 'Transition.biasedShape', 'Transition.exactlySix', 'Transition.broadGradient', 'Transition.branchPeak', 'Transition.persists', 'Transition.globalBracket', 'Transition.before', 'Transition.after', 'Transition.uniqueContact'])
    expected.update(['LowFive.core', 'LowFive.fourSlopes', 'LowFive.minPair', 'LowFive.uniformOnlyFive', 'LowFive.smoothing', 'LowFive.uniqueLists', 'LowFive.firstLossLower', 'Replay.Lower.shape', 'Replay.Window.shape', 'Replay.windowFits', 'Replay.lowerFits', 'Replay.assemble', 'Replay.trees', 'Replay.regions', 'Support45.quadratic', 'Replay.transition', 'Collar.supportFrom', 'Collar.flatMatrix', 'Collar.heavyMatrix', 'Collar.uniform', 'Collar.biased', 'Replay.fromPrices', 'PriceBounds.lower_log', 'PriceBounds.upper_power', 'PriceBounds.weightedTest', 'PriceBounds.lower', 'PriceBounds.upper', 'PriceBounds.upperU', 'PriceBounds.payout', 'PriceBounds.paidPrice', 'PriceBounds.bills_sound', 'PriceBounds.windowAccepted', 'PriceBounds.lowerAccepted', 'PriceBounds.toWeighted', 'Replay.fromIntegers'])
    require(expected<=names,"Missing count declarations")
    growth=HERE/"lean"/"growth"
    require(manifest(growth)=={"Proportional.lean","Proportional.log","verify.ps1","README.md"},"Growth manifest")
    proof=(growth/"Proportional.lean").read_text(encoding="utf-8-sig")
    require(proof.splitlines()[:3736]==src.splitlines()[:3736],"Shared prefix differs")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b",proof),"Unexpected growth source")
    out=(growth/"Proportional.log").read_text(encoding="utf-8-sig").splitlines()
    require(len(out)==proof.count("#print axioms")==74 and out[:47]==reports[:47],"Growth prefix reports")
    new=re.findall(r"^#print axioms (\w+)$",proof.split("namespace Growth\n",1)[1],re.M)
    require(len(set(new))==len(new)==27 and {"integerRule","uniformTuples","biasedTuples","optimalLimit",
        "uniformLimit","gainLimit","classification","densityOne","decimal","fixedLoss"}<=set(new),"Growth declarations")
    require(out[47:]==[f"'Growth.{key}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for key in new],"Growth reports")
    print("PASS Theorem 10 reports (47 shared and 27 from Growth).")
    print(f"PASS: {len(files)} archived files and 275 selected Lean dependency reports.")
    print("For a fresh certificate replay run python transition/run.py. See README.md for Lean.")

if __name__=="__main__":
    main()
