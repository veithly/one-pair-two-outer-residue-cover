"use strict";
function integer(x,label,min=0n){
 const v=typeof x==="bigint"?x:Number.isSafeInteger(x)?BigInt(x):-1n;
 if(v<min)throw new RangeError(label+" must be an exact integer >= "+min);return v;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function min(a,b){return a<b?a:b;}
function coverModel(moduli,budgets,opts){
 if(!Array.isArray(moduli)||!Array.isArray(budgets)||moduli.length!==4||budgets.length!==4)throw new TypeError("need four ordered moduli and four budgets");
 if(!opts||typeof opts!=="object"||Array.isArray(opts))throw new TypeError("options must be an object");
 const d=moduli.map(x=>integer(x,"modulus",1n)), asked=budgets.map(x=>integer(x,"budget"));
 if(new Set(d).size!==4)throw new RangeError("merge equal moduli before solving");
 const g=d.reduce(gcd), a=d.map(x=>x/g), h=gcd(a[0],a[1]), A=a[0]/h,B=a[1]/h,C=a[2],D=a[3];
 if(gcd(C,D)!==1n||[C,D].some(x=>gcd(x,a[0])!==1n||gcd(x,a[1])!==1n))throw new RangeError("outer coordinates must be mutually coprime and coprime to the first pair");
 const mode=opts.mode??"atMost", distinct=opts.distinct??true;
 if(!["atMost","exact"].includes(mode)||typeof distinct!=="boolean")throw new RangeError("invalid phase-count mode");
 if(mode==="exact"&&distinct&&asked.some((x,i)=>x>d[i]))throw new RangeError("impossible exact distinct count");
 const cap=[A,B,C,D], effective=asked.map((x,i)=>min(x,d[i])), u=effective.map((x,i)=>x/cap[i]), r=effective.map((x,i)=>x%cap[i]);
 const M=g*h*A*B*C*D,period=integer(opts.period??M,"period",1n);
 if(period%M)throw new RangeError("period must be a multiple of the least period");
 return {d,asked,g,h,A,B,C,D,cap,effective,u,r,M,period,mode,distinct};
}
// The first two moduli are the possible extra-overlap pair.
function maxOnePairTwoOuterCoverage(moduli,budgets,opts={}){
 const s=coverModel(moduli,budgets,opts),{u,r,g,h,A,B,C,D,M}=s, Fo=u[2]+u[3], Fi=u[0]+u[1],L=g*h;
 const whole=Fo>=g||Fi>=h*(g-Fo), plan=[];
 if(whole){
   const first=min(Fo,g)*h;
   for(let i=0;i<4;i++){
     const n=i<2?L:g;
     const start=(i===0?first:i===1?first+u[0]:i===2?0n:u[2])%n;
     plan.push({fullStart:start,fullCount:u[i],partial:r[i]?(start+u[i])%n:null});
   }
   return {...s,Fo,Fi,liveInner:0n,complete:true,uncoveredInLeastPeriod:0n,deficitLowerBound:0n,coveredInLeastPeriod:M,covered:s.period,plan,comparison:[]};
 }
 const available=g-Fo,R=h*available-Fi,start=Fo*h,W=C*D,P=A*B,a=r[0]*B,b=r[1]*A, both=r[0]*r[1];
 const active=[2,3].filter(i=>r[i]), cases=[];
 if(!active.length)cases.push({tag:"none",layout:[]});
 else{
   cases.push({tag:active.length===1?"single":"share",layout:[active]});
   if(active.length===2&&available>=2n)cases.push({tag:"separate",layout:[[2],[3]]});
 }
 const comparison=[];let best=null;
 for(const option of cases){
   const groups=option.layout.map(axes=>({axes,weight:(C-(axes.includes(2)?r[2]:0n))*(D-(axes.includes(3)?r[3]:0n))}));
   groups.sort((x,y)=>x.weight<y.weight?-1:x.weight>y.weight?1:0);
   const flat=[], outerPartial=[null,null];let left=R, cursor=start,naked=0n;
   for(let j=0;j<groups.length;j++){
     const block=groups[j];for(const axis of block.axes)outerPartial[axis-2]=Fo+BigInt(j);
     const n=min(h,left);if(n){flat.push({start:cursor,count:n,w:block.weight});naked+=P*n*block.weight;left-=n;}
     cursor+=h;
   }
   if(left){flat.push({start:cursor,count:left,w:W});naked+=P*left*W;}
   const T=flat.at(-1), U=T.count>=2n?T:flat.at(-2), p1=T.start,p2=U?(U===T?T.start+1n:U.start):null;
   let gain=T.w*(a+b-both), pa=p1,pb=p1;
   if(U){
     const split=T.w*(a>=b?a:b)+U.w*(a>=b?b:a);
     if(split>gain){gain=split;pa=a>=b?p1:p2;pb=a>=b?p2:p1;}
   }
   const row={tag:option.tag,uncovered:naked-gain,baseUncovered:naked,innerPartialGain:gain,pa,pb,outerPartial,liveSegments:flat};
   comparison.push(row);if(best===null||row.uncovered<best.uncovered)best=row;
 }
 const starts=[(start+R)%L,(start+R+u[0])%L,0n,u[2]];
 const partials=[r[0]?best.pa:null,r[1]?best.pb:null,...best.outerPartial];
 for(let i=0;i<4;i++)plan.push({fullStart:starts[i],fullCount:u[i],partial:partials[i]});
 const deficitLowerBound=R*s.cap.reduce((z,x,i)=>z*(x-r[i]),1n);
 const uncoveredInLeastPeriod=best.uncovered, coveredInLeastPeriod=M-uncoveredInLeastPeriod;
 return {...s,Fo,Fi,liveInner:R,complete:false,uncoveredInLeastPeriod,deficitLowerBound,coveredInLeastPeriod,
   covered:coveredInLeastPeriod*(s.period/M),plan,chosenOuterLayout:best.tag,comparison};
}

function expandOnePairTwoOuterWitness(result,maxOutput=100000n){
 if(!result||typeof result!=="object")throw new TypeError("need a compact result");
 const opts={mode:result.mode,distinct:result.distinct,period:result.period}, s=coverModel(result.d,result.asked,opts);
 const want=(s.mode==="exact"?s.asked:s.effective).reduce((a,b)=>a+b,0n);
 if(want>integer(maxOutput,"maxOutput",1n)||want>=4294967296n)throw new RangeError("explicit witness exceeds guard");
 const {d,g,h,cap,u,r,asked,effective,mode,plan}=maxOnePairTwoOuterCoverage(s.d,s.asked,opts), out=[];
 for(let i=0;i<4;i++){
   const inner=i<2, width=inner?g*h:g, p=plan[i];
   const emit=(block,size)=>{
     const a=inner?block/h+g*(block%h):block;
     for(let z=0n;z<size;z++)out.push([d[i],a+width*z]);
   };
   for(let j=0n;j<u[i];j++)emit((p.fullStart+j)%width,cap[i]);
   if(r[i])emit(p.partial,r[i]);
   if(mode==="exact")for(let j=effective[i];j<asked[i];j++)out.push([d[i],0n]);
 }
 return out;
}

module.exports={maxOnePairTwoOuterCoverage,expandOnePairTwoOuterWitness};
