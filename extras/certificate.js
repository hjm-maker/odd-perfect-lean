"use strict";
// Verify necessary conditions for the overlap Q of an odd perfect number.
// All modular and size tests are exact for the declared range. No libraries.
const limit=4000000, P=5040, bound=1200;
function prime(p) {
  for (let i=2; i*i<=p; ++i) if (p%i===0) return false;
  return p>=2;
}
const small=[], mods=[];
for(let p=3;p<P+2;p+=2) if(prime(p)){
  if(p<bound) small.push(p);
  if(P%(p-1)===0) mods.push(p);
}
function factor(n){
  const b=new Map();
  for(let p=3;p*p<=n;p+=2) while (n%p===0){
    b.set(p,(b.get(p)||0)+1); n/=p;
  }
  if(n>1) b.set(n,1);
  return b;
}
function subsets(S){
  const a=[[]];
  for(const s of S) a.push(...a.map(t=>t.concat(s)));
  return a;
}
function power(a,j,p){
  let y=1;
  for(;j;j=Math.floor(j/2)){
    if(j%2) y=(y*a)%p;
    a=(a*a)%p;
  }
  return y;
}
function oddOrder(p,r){
  let d=r-1;
  while(d%2===0)d/=2;
  return power(p%r,d,r)===1;
}
const patterns=new Map();
function admissible(p,b,D){
  // D lists the odd primes of odd valuation in the regular row for p.
  if(!D.length)return p===3 && b<=3;
  if(D.some(r=>!oddOrder(p,r)))return false;
  const d=D.reduce((a,r)=>a*r,1);
  if(power(d%p,(p-1)/2,p)!==1 || (p%4===3&&d%4!==1))return false;
  if(d===3||d===5){
    if(b+2>d)return false;
    const u=BigInt(p), v=BigInt(d);
    const n=(u**v-1n)/(u-1n);
    if(n%v!==0n)return false;
    let z=n/v,y=z;
    while(y*y>z)y=(y+z/y)/2n;
    return y*y===z;
  }
  // If 3 divides ord_d(p) and p != 1 mod 3, the two factors
  // S_{n/3}(p), Phi_3(p^{n/3}) are coprime; the latter is never square.
  if(D.length===1 && p%3!==1 && (d-1)%3===0) {
    let t=d-1;
    while(t%3===0)t/=3;
    if(power(p%d,t,d)!==1){
      for(const m of (p===3?[3,15]:[3])) {
        if(m<b+2)continue;
        const u=BigInt(p), v=BigInt(d);
        const n=(u**BigInt(m)-1n)/(u-1n);
        if(n%v!==0n)continue;
        const z=n/v; let y=z;
        while(y*y>z)y=(y+z/y)/2n;
        if(y*y===z)return true;
      }
      return false;
    }
  }
  const key=p+":"+d;
  if(patterns.has(key))return patterns.get(key);
  // n=a+1 is odd. If S_n(p)=d*y^2, then it is d times a square
  // modulo every test prime. Test all odd n modulo P simultaneously.
  let candidates=null;
  for(const ell of mods) {
    if(p%ell===0 || (p%ell===1&&P%ell!==0))continue;
    const m=p%ell===1 ? ell : (ell-1)/2;
    const qr=new Uint8Array(ell);
    for(let i=0;i<ell;++i)qr[((d%ell)*i*i)%ell]=1;
    const good=new Uint8Array(m);
    const x=p%ell, xx=x*x%ell;
    let s=1;
    for(let i=0;i<m;++i){
      good[i]=qr[s];
      s=(s*xx+x+1)%ell;
    }
    if(candidates===null)candidates=Array.from({length:P/2},(_,i)=>i);
    candidates=candidates.filter(i=>good[i%m]);
    if(!candidates.length){patterns.set(key,false);return false;}
  }
  patterns.set(key,true);
  return true;
}
function h(p,a){
  let u=BigInt(p),v=u**BigInt(a);
  return [u*v-1n,v*(u-1n)];
}
function mul(f,g){return [f[0]*g[0],f[1]*g[1]];}
function above(f){return f[0]>2n*f[1];}
function top(p){return [BigInt(p),BigInt(p-1)];}
function checkUpper(roots,low,z,rem,exact3){
  let up=[1n,1n];
  for (const p of roots)up=mul(up,p===3&&exact3?h(3,2):top(p));
  const pool=small.filter(p=>!roots.includes(p)&&!above(mul(low,h(p,p%4===1?1:2))));
  // Overcount by allowing independent choices for the special prime,
  // a regular row with the outside special prime, and the square exception.
  if(!z){
    const p=pool.find(p=>p%4===1)||bound+1;
    up=mul(up,above(mul(low,h(p,5)))?h(p,1):top(p));
  }
  if(rem.get(0))up=mul(up,top(pool[0]||bound+1));
  if(pool.includes(3) &&
     (roots.includes(11) || rem.get(0) ||
      subsets([...rem.keys()].filter(r=>r && rem.get(r))).slice(1)
        .some(D=>admissible(11,0,D))) &&
     !above(mul(low,mul(h(3,4),roots.includes(11)?[1n,1n]:h(11,2)))))
    up=mul(up,top(3));
  let n=0, R=[];
  for(const [r,c] of rem)if(r&&c>0){R.push(r);n+=c;}
  const sets=subsets(R).slice(1);
  for(const p of pool){
    if(n===0||up[0]>=2n*up[1])break;
    if(sets.some(D=>admissible(p,0,D))){
      up=mul(up,top(p));--n;
    }
  }
  while(n-->0)up=mul(up,top(bound+1));
  return up[0]>=2n*up[1];
}
function feasible(Q){
  const B=factor(Q), R=[...B.keys()];
  let pairs=0;
  for(const c of B.values())pairs+=Math.floor((c+1)/2);
  if(pairs<4)return false;
  for(const z of [0,...R.filter(r=>r%4===1)]){
    const left=new Map(), rows=R.filter(p=>p!==z);
    let low=[1n,1n];
    for(const [r,c] of B) {
      const cap=c+1-((c+1-Number(r===z))%2);
      left.set(r,cap);
      const a=r===z?4*Math.ceil(c/4)+1:2*Math.ceil((c+1)/2);
      low=mul(low,h(r,a));
    }
    if(above(low))continue;
    if(!z)left.set(0,1);
    const pat=[];
    function visit(i,roots,rows,low){
      if(i===rows.length){
        let free=0;
        for(const c of left.values())free+=c;
        if(rows.length+free+Number(!roots.includes(3))<9)return false;
        // A singleton d=13 at p=3 forces m=3 (m=15 fails).
        const exact3=rows[0]===3 && pat[0].length===1 && pat[0][0]===13;
        if(!checkUpper(roots,low,z,left,exact3))return false;
        return {Q,z,rows,pat:pat.slice(),remaining:[...left]};
      }
      const p=rows[i], b=B.get(p)||0;
      const allowed=R.filter(r=>r!==p&&left.get(r)>0);
      const choices=subsets(allowed).filter(D=>admissible(p,b,D));
      // A special prime outside R occurs to odd exponent in just one row.
      // Ignore any additional odd factors in that row; this relaxes the test.
      if(left.get(0))choices.push([0]);
      for(const D of choices){
        let f=low,nodes=roots,rr=rows;
        if(!D.length){
          // Only sigma(3^4)=11^2 is a square in a regular row.
          f=mul(f,h(3,4));const g=h(3,2*Math.ceil((b+1)/2));
          f=mul(f,[g[1],g[0]]);
          if(!roots.includes(11)){
            nodes=roots.concat(11);rr=rows.concat(11);
            f=mul(f,h(11,2));
          }
          if(above(f))continue;
        }
        for(const r of D)left.set(r,left.get(r)-1);
        pat.push(D);
        const v=visit(i+1,nodes,rr,f);
        pat.pop();
        for(const r of D)left.set(r,left.get(r)+1);
        if(v)return v;
      }
      return false;
    }
    const v=visit(0,R,rows,low);
    if(v)return v;
  }
  return false;
}
function scan(){
  let tested=0, survivors=[];
  for(let Q=1;Q<limit;Q+=2){
    ++tested;
    const v=feasible(Q);
    if(v)survivors.push(v);
  }
  return {limit,tested,survivors};
}
console.log(JSON.stringify(scan()));
