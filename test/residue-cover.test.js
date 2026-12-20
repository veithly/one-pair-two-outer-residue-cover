'use strict';

const test=require('node:test');
const assert=require('node:assert/strict');
const {maxOnePairTwoOuterCoverage,expandOnePairTwoOuterWitness}=require('../index.js');
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function check(ok,msg){assert.ok(ok,msg);}
function pop(v){v-=((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return Math.imul((v+(v>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
function masks(m,L){
 const n=1<<m,lanes=Math.ceil(L/32), basis=Array.from({length:lanes},()=>new Uint32Array(m));
 for(let x=0;x<L;x++)basis[x>>>5][x%m]|=1<<(x&31);
 const rows=Array.from({length:lanes},()=>new Uint32Array(n)), w=new Uint8Array(n);
 for(let j=1;j<n;j++){
   const b=j&-j,k=j^b,r=31-Math.clz32(b);w[j]=w[k]+1;
   for(let p=0;p<lanes;p++)rows[p][j]=rows[p][k]|basis[p][r];
 }
 return {n,w,rows,lanes};
}
function index(q,dim){let x=0;for(let i=0;i<4;i++)x=x*dim[i]+q[i];return x;}
function literalOracle(d,L){
 const [A,B,C,D]=d.map(m=>masks(m,L)), dim=d.map(m=>m+1),best=new Uint32Array(dim.reduce((x,y)=>x*y,1));
 for(let i=0;i<A.n;i++)for(let j=0;j<B.n;j++)for(let k=0;k<C.n;k++){
   const base=((A.w[i]*dim[1]+B.w[j])*dim[2]+C.w[k])*dim[3];
   for(let l=0;l<D.n;l++){
     let value=0;for(let p=0;p<A.lanes;p++)value+=pop(A.rows[p][i]|B.rows[p][j]|C.rows[p][k]|D.rows[p][l]);
     const z=base+D.w[l];if(value>best[z])best[z]=value;
   }
 }
 return {best,dim,tuples:A.n*B.n*C.n*D.n};
}
function actualCoverage(L,phases){
 const pp=phases.map(([d,r])=>[Number(d),Number(r)]);
 let n=0;for(let x=0;x<L;x++)if(pp.some(([d,r])=>x%d===r))n++;return n;
}
function witness(s,L){
 const p=expandOnePairTwoOuterWitness(s), q=[0n,0n,0n,0n], seen=new Set();
 for(const [d,r] of p){
   const i=s.d.indexOf(d), key=d+":"+r;
   check(i>=0&&r>=0n&&r<d,"bad literal phase");
   if(s.distinct)check(!seen.has(key),"repeated phase");
   seen.add(key);q[i]++;
 }
 check(q.every((x,i)=>x===(s.mode==="exact"?s.asked[i]:s.effective[i])),"literal budget count");
 check(BigInt(actualCoverage(L,p))===s.coveredInLeastPeriod,"literal witness volume");
}
function enumeratedVectors(cap,n,limit){
 const vec=[],x=[];
 function gen(j,sum){
   if(j===n){vec.push({x:x.slice(),sum});return;}
   for(let i=0;i<=cap&&sum+i<=limit;i++){x.push(i);gen(j+1,sum+i);x.pop();}
 }
 gen(0,0);return vec;
}
function sideOracle(g,h,A,B,maxA,maxB){
 const U=enumeratedVectors(A,g*h,maxA),V=enumeratedVectors(B,g*h,maxB),out=[];
 for(const u of U)for(const v of V){
   const residual=Array(g).fill(0);
   for(let j=0;j<g;j++)for(let r=0;r<h;r++){const q=j*h+r;residual[j]+=(A-u.x[q])*(B-v.x[q]);}
   out.push({residual,k:[u.sum,v.sum]});
 }
 return out;
}
function unrestrictedOracle(g,h,k,A,B,C,D,q){
 const X=sideOracle(g,h,A,B,q[0],q[1]),Y=sideOracle(g,k,C,D,q[2],q[3]);
 const dim=q.map(k=>k+1),best=new Uint32Array(dim.reduce((x,y)=>x*y,1)),L=g*h*k*A*B*C*D;
 for(const u of X)for(const v of Y){
   let loss=0;for(let j=0;j<g;j++)loss+=u.residual[j]*v.residual[j];
   const z=((u.k[0]*dim[1]+u.k[1])*dim[2]+v.k[0])*dim[3]+v.k[1],s=L-loss;
   if(s>best[z])best[z]=s;
 }
 return {dim,best,L,tuples:X.length*Y.length};
}
function queryAt(i,dim){
 const out=[];for(let j=3;j>=0;j--){out[j]=i%dim[j];i=Math.floor(i/dim[j]);}
 return out;
}

function rigidity(s,stats){
 if(s.complete){check(s.uncoveredInLeastPeriod===0n,"complete criterion");return;}
 const {R,active,part}= {R:s.liveInner,active:[s.r[2]>0n,s.r[3]>0n],part:s.r[0]>0n||s.r[1]>0n};
 const eq=s.uncoveredInLeastPeriod===s.deficitLowerBound;
 const expect=R===1n||(!part&&(!active.some(Boolean)||R<=s.h));
 check(s.uncoveredInLeastPeriod>=s.deficitLowerBound&&eq===expect,"deficit lower bound and exact equality");
 stats.deficitQueries++;if(eq)stats.deficitEquality++;
 const a=s.comparison.find(x=>x.tag==="share"), b=s.comparison.find(x=>x.tag==="separate");
 if(!a||!b)return;
 const gap=a.uncovered-b.uncovered;
 if(R<=s.h){
   check(gap<0n,"all live in one outer: sharing strictly favorable");stats.shareRigid++;
 }
 if(R>=2n*s.h+2n){
   check(gap===s.h*s.A*s.B*s.r[2]*s.r[3]&&gap>0n,"many live blocks exact separation advantage");stats.splitRigid++;
 }
 if(R>=s.h+2n&&R<=2n*s.h){
   const strong=s.r[2]*s.D>s.r[3]*s.C?2:3, weak=5-strong,N=s.cap[strong],u=s.r[strong],v=s.r[weak];
   const signed=s.A*s.B*N*(R-2n*s.h)+s.h*u*s.A*s.B-N*(s.r[0]*s.B+s.r[1]*s.A);
   check(gap===v*signed&&gap!==0n,"untied intermediate threshold");
   if(gap>0n)stats.midSplit++;else stats.midShare++;
 }
}

test('one live inner block attains the product deficit',()=>{
 const a=maxOnePairTwoOuterCoverage([8,12,10,14],[5,4,1,2]);
 assert.equal(a.M,840n);assert.equal(a.liveInner,1n);assert.equal(a.covered,800n);
 assert.equal(a.uncoveredInLeastPeriod,40n);assert.equal(a.deficitLowerBound,40n);verify(a,840);
});

test('intermediate threshold gives both strict optimal layouts',()=>{
 const d=[8,12,10,14],a=maxOnePairTwoOuterCoverage(d,[1,2,4,2]),b=maxOnePairTwoOuterCoverage(d,[1,2,2,1]);
 assert.equal(a.chosenOuterLayout,'separate');assert.equal(a.covered,631n);
 assert.equal(b.chosenOuterLayout,'share');assert.equal(b.covered,449n);
 verify(a,840);verify(b,840);
 const c=maxOnePairTwoOuterCoverage([12,18,15,21],[1,2,1,2]);
 assert.equal(c.liveInner,6n);assert.equal(c.comparison[0].uncovered-c.comparison[1].uncovered,24n);
 verify(c,1260);
});

test('saturation by two complete outer classes or by inner blocks in the rest',()=>{
 const d=[8,12,10,14];
 const a=maxOnePairTwoOuterCoverage(d,[0,0,5,7]),b=maxOnePairTwoOuterCoverage(d,[4,0,5,0]);
 for(const x of [a,b]){assert.equal(x.complete,true);assert.equal(x.covered,840n);verify(x,840);}
});

test('exact counts, repeated phases, and whole-period scaling',()=>{
 const d=[2,4,3,5],q=[3,6,2,7];
 assert.throws(()=>maxOnePairTwoOuterCoverage(d,q,{mode:'exact'}),RangeError);
 const x=maxOnePairTwoOuterCoverage(d,q,{mode:'exact',distinct:false,period:180n});
 assert.equal(x.covered,180n);verify(x,60);
 const y=maxOnePairTwoOuterCoverage(d,[1,2,1,2],{mode:'exact',period:180n});
 assert.equal(y.covered,3n*y.coveredInLeastPeriod);verify(y,60);
});

test('independent literal four-family phase-mask enumeration',()=>{
 const stats={deficitQueries:0,deficitEquality:0,shareRigid:0,splitRigid:0,midSplit:0,midShare:0};
 for(const d of [[2,4,3,5],[3,6,5,7],[4,6,5,7],[2,3,5,7]]){
  const L=Number(d.map(BigInt).reduce((a,b)=>a*b/gcd(a,b),1n)),o=literalOracle(d,L);
  for(let p=0;p<o.best.length;p++){
   const s=maxOnePairTwoOuterCoverage(d,queryAt(p,o.dim));
   assert.equal(s.covered,BigInt(o.best[p]));rigidity(s,stats);
   if(p%17===0)verify(s,L);
  }
 }
});

test('unrestricted occupancy oracle and exact rigidity comparisons',()=>{
 const stats={deficitQueries:0,deficitEquality:0,shareRigid:0,splitRigid:0,midSplit:0,midShare:0};
 for(const [g,h,A,B,C,D,q] of [[2,2,2,3,5,7,[5,4,4,3]],[3,2,1,2,3,5,[3,4,3,3]],[4,2,2,3,5,7,[3,3,2,2]]]){
  const d=[g*h*A,g*h*B,g*C,g*D],o=unrestrictedOracle(g,h,1,A,B,C,D,q);
  for(let p=0;p<o.best.length;p++){
   const s=maxOnePairTwoOuterCoverage(d,queryAt(p,o.dim));
   assert.equal(s.covered,BigInt(o.best[p]));rigidity(s,stats);
   if(p%31===0)verify(s,o.L);
  }
 }
 assert.ok(stats.deficitEquality&&stats.shareRigid&&stats.splitRigid&&stats.midSplit&&stats.midShare);
});

test('huge period, guarded expansion, and revalidated witness recipe',()=>{
 const g=1n<<100n,h=3n**33n,A=2n**64n,B=5n**30n,C=7n**25n,D=11n**21n,d=[g*h*A,g*h*B,g*C,g*D];
 const x=maxOnePairTwoOuterCoverage(d,[1n,1n,1n,1n]);assert.equal(x.covered,d.reduce((s,a)=>s+x.M/a,0n));
 assert.equal(expandOnePairTwoOuterWitness({...x,plan:[{fullCount:1n<<999n}]},4n).length,4);
 const z=maxOnePairTwoOuterCoverage(d,[d[0],0n,0n,0n]);
 assert.throws(()=>expandOnePairTwoOuterWitness(z,100n),RangeError);
});

test('unsupported overlap and invalid inputs rejected',()=>{
 assert.throws(()=>maxOnePairTwoOuterCoverage([2,4,3,9],[1,1,1,1]),RangeError); // Last pair overlaps.
 assert.throws(()=>maxOnePairTwoOuterCoverage([6,10,15,7],[1,1,1,1]),RangeError);
 assert.throws(()=>maxOnePairTwoOuterCoverage([2,4,3,3],[1,1,1,1]),RangeError);
 assert.throws(()=>maxOnePairTwoOuterCoverage([2,4,3,5],[1,1,1,1],{period:58n}),RangeError);
 assert.throws(()=>maxOnePairTwoOuterCoverage([2,4,3,5],[1,1,-1,1]),RangeError);
});

function verify(s,L){witness(s,L);}
