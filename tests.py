"""Independent small checks plus malformed-certificate rejection tests."""
from math import gcd,isqrt
from pathlib import Path
import subprocess,sys,tempfile

def check(ok,why):
    if not ok:
        raise ValueError(why)
def direct(x):
    return sum(x%d==0 for d in range(1,x+1))
def pairs(x):
    return 2*sum(x%d==0 for d in range(1,isqrt(x)+1))-(x>0 and isqrt(x)**2==x)
def case(n):
    return max(i+t[i] for i in range(n))
t=[direct(i) for i in range(4097)]
check(t[0]==0 and t[1]==1 and t[24]==8,"values")
for i in range(1,len(t)):
    check(t[i]==pairs(i),"pair count")
    for d in range(1,isqrt(i-1)+1):
        if i%d==0:
            check(2*t[d]<=t[i],"small-divisor bound")
for n in range(1,1025):
    ok=case(n)<=n+2
    shifts=all(t[n-k]<=k+2 for k in range(1,n))
    fail=any(t[n-k]>=k+3 for k in range(1,n))
    check(ok==shifts and ok!=fail,"shift transfer")
check(case(24)==26 and case(25)==32,"boundary")
check(any(t[24-k]>=k+2 for k in range(1,24)),"undetected off-by-one")
check(2*t[2]>t[4],"no square equality counterexample")
print("small direct comparisons 1..4096, shift and maximum 1..1024, equality controls",flush=True)
files=Path("certificate.txt").read_text().splitlines()
header=files[0].split()
check(len(files)==int(header[-1])+1 and len(files)>2,"test inputs")
L=10**23
B=104*10**21
check(header[1:3]==[str(L),str(B)],"base endpoints")
# Run all failures through the actual certificate reader.
def change(s,j,v):
    a=s.split()
    a[j]=str(v)
    return ' '.join(a)
def negative(label,rows,expected):
    with tempfile.TemporaryDirectory(dir=".") as home:
        path=Path(home)/"broken.txt"
        path.write_text('\n'.join(rows)+'\n')
        p=subprocess.run([sys.argv[1],str(path)],capture_output=True,text=True,timeout=30)
        check(p.returncode==1 and "REJECT "+expected in p.stderr,label+" "+p.stderr)
        print(label,p.stderr.strip(),flush=True)
negative("lower endpoint",[change(files[0],1,L+1)]+files[1:],"endpoints")
negative("upper endpoint",[change(files[0],2,B-1)]+files[1:],"endpoints")
negative("omitted last row",files[:-1],"missing or oversized field")
def path_order(line):
    n=int(line.split()[0])
    m=360360
    address=[]
    for p in (2,3,2,2,19,17,29,23,31):
        address.append((n//m)%p)
        m*=p
    return address
trim=files.copy()
trim.remove(min(files[1:],key=path_order))
trim[0]=change(files[0],-1,len(trim)-1)
negative("omission with adjusted header",trim,"missing fallback")
negative("duplicate",[files[0],files[2]]+files[2:],"duplicate")
negative("extra row",files+[files[1]],"extra records")
for j,v in [(0,L),(1,0),(2,1),(2,300000000001)]:
    negative("corrupt field "+str(j),[files[0],change(files[1],j,v)]+files[2:],"invalid certificate")
