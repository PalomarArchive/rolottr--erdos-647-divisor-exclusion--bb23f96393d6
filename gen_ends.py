from pathlib import Path
from math import ceil
# Regenerate compressed inputs for the two kernel computations.
divs = [[] for _ in range(65536)]
for a in range(1,65536):
    for d in range(a,65536,a):
        divs[d].append(a)

def row(n):
    for d in range(2,65536):
        k = n % d
        q = (k+4)//2
        if k and q <= len(divs[d]) and d*d < n-k:
            return [d]+divs[d][:q]
    raise ValueError(n)

def write(name, data_name, a, b):
    q = a//360360+1
    count = (b//360360-q+32)//32
    data = []
    for j in range(count):
        z=[]
        for i in range(32):
            z.extend(row((q+j*32+i)*360360))
        data.append("0x"+''.join(f'{x:04x}' for x in z[::-1]))
    return f"""
private def {data_name} : List ℕ := [
  """+",\n  ".join(data)+f"""]

public theorem {name} : ∀ n : ℕ, {a} < n → n ≤ {b} → ¬Good n :=
  from_series (q := {q}) {data_name} (by decide) (by decide) (by decide)
    (by decide +kernel)
"""
L=10**23
H=104*10**21
print(Path("Ends.base").read_text()+write("leftEnd_thm","leftEndData",L,L+10**9)
      +write("rightEnd_thm","rightEndData",H-10**9,H)+"\nend Barrier")
