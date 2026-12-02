import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const U=0,F=1,E=2;
function L(n,c,o){
let l=n.length,k=c.length,pF=new Int16Array(l+1),pE=new Int16Array(l+1);
for(let i=0;i<l;i++){pF[i+1]=pF[i]+(n[i]===F?1:0);pE[i+1]=pE[i]+(n[i]===E?1:0);}
let a=(x,y)=>pF[y]-pF[x]===0,e=(x,y)=>pE[y]-pE[x]===0,W=l+1,f=new Uint8Array((k+1)*W);
for(let i=0;i<=l;i++)f[i]=a(0,i)?1:0;
for(let j=1;j<=k;j++){
let m=c[j-1];
for(let i=1;i<=l;i++){
let v=n[i-1]!==F&&f[j*W+i-1]?1:0,s=i-m;
if(!v&&s>=0&&e(s,i)){
if(j===1)v=f[s]?1:0;
else if(s>=1&&n[s-1]!==F&&f[(j-1)*W+s-1])v=1;
}
f[j*W+i]=v;
}
}
if(!f[k*W+l])return false;
let W2=l+2,b=new Uint8Array((k+1)*W2);
for(let i=0;i<=l;i++)b[k*W2+i]=a(i,l)?1:0;
for(let j=k-1;j>=0;j--){
let m=c[j];
for(let i=l-1;i>=0;i--){
let v=n[i]!==F&&b[j*W2+i+1]?1:0,d=i+m;
if(!v&&d<=l&&e(i,d)){
if(j===k-1)v=b[k*W2+d]?1:0;
else if(d<l&&n[d]!==F&&b[(j+1)*W2+d+1])v=1;
}
b[j*W2+i]=v;
}
}
let d=new Int16Array(l+1);
for(let j=0;j<k;j++){
let m=c[j];
for(let s=0;s+m<=l;s++){
if(!e(s,s+m))continue;
let x=j===0?f[s]:s>=1&&n[s-1]!==F&&f[j*W+s-1];
if(!x)continue;
let q=s+m,y=j===k-1?b[k*W2+q]:q<l&&n[q]!==F&&b[(j+1)*W2+q+1];
if(!y)continue;
d[s]++;d[q]--;
}
}
let r=0;
for(let i=0;i<l;i++){
r+=d[i];
let g=r>0,h=n[i]!==F;
if(h){h=false;for(let j=0;j<=k;j++)if(f[j*W+i]&&b[j*W2+i+1]){h=true;break;}}
if(!g&&!h)return false;
o[i]=g&&h?U:g?F:E;
}
return true;
}
function C(c){
let o=[],r=0;
for(let x of c){if(x===F)r++;else if(r>0){o.push(r);r=0;}}
if(r>0)o.push(r);
return o;
}
function V(p,g){
let{W:w,H:h,rows:R,cols:O}=p,s=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
for(let y=0;y<h;y++)if(!s(C(g.subarray(y*w,(y+1)*w)),R[y]))return false;
for(let x=0;x<w;x++){let c=[];for(let y=0;y<h;y++)c.push(g[y*w+x]);if(!s(C(c),O[x]))return false;}
return true;
}
function P(p,g,B,d,c){
let{W:w,H:h,rows:R,cols:O}=p,r=d||new Uint8Array(h).fill(1),t=c||new Uint8Array(w).fill(1),b=new Int8Array(w),o=new Int8Array(w),x=new Int8Array(h),y=new Int8Array(h),k=0;
for(let m=true;m;){
m=false;
for(let j=0;j<h;j++){
if(!r[j])continue;
r[j]=0;
let u=0;
for(let i=0;i<w;i++){b[i]=g[j*w+i];if(b[i]===U)u++;}
if(!u)continue;
if(++k>B)return{status:'stuck',work:k};
if(!L(b,R[j],o))return{status:'contradiction',work:k};
for(let i=0;i<w;i++)if(o[i]!==b[i]){g[j*w+i]=o[i];t[i]=1;m=true;}
}
for(let i=0;i<w;i++){
if(!t[i])continue;
t[i]=0;
let u=0;
for(let j=0;j<h;j++){x[j]=g[j*w+i];if(x[j]===U)u++;}
if(!u)continue;
if(++k>B)return{status:'stuck',work:k};
if(!L(x,O[i],y))return{status:'contradiction',work:k};
for(let j=0;j<h;j++)if(y[j]!==x[j]){g[j*w+i]=y[j];r[j]=1;m=true;}
}
}
for(let i=0;i<g.length;i++)if(g[i]===U)return{status:'stuck',work:k};
return{status:V(p,g)?'solved':'contradiction',work:k};
}
function T(p,g,B){
let w=0,r=P(p,g,B);
w+=r.work;
if(r.status!=='stuck'||w>B)return{status:r.status,work:w};
let t=(cell,v,b)=>{
let q=g.slice();
q[cell]=v;
let d=new Uint8Array(p.H),c=new Uint8Array(p.W);
d[(cell/p.W)|0]=1;c[cell%p.W]=1;
let z=P(p,q,b,d,c);
return{g:q,status:z.status,work:z.work};
};
for(let m=true;m;){
m=false;
for(let cell=0;cell<g.length;cell++){
if(g[cell]!==U)continue;
let a=t(cell,F,B-w);
w+=a.work;
if(a.status==='solved'){g.set(a.g);return{status:'solved',work:w};}
let b=t(cell,E,B-w);
w+=b.work;
if(w>B)return{status:'stuck',work:w};
if(b.status==='solved'&&a.status==='contradiction'){g.set(b.g);return{status:'solved',work:w};}
if(a.status==='contradiction'&&b.status==='contradiction')return{status:'contradiction',work:w};
let n=false;
if(a.status==='contradiction'){g.set(b.g);n=true;}
else if(b.status==='contradiction'){g.set(a.g);n=true;}
else{
for(let i=0;i<g.length;i++)if(g[i]===U&&a.g[i]!==U&&a.g[i]===b.g[i]){g[i]=a.g[i];n=true;}
if(n){r=P(p,g,B-w);w+=r.work;if(r.status!=='stuck')return{status:r.status,work:w};}
}
if(n)m=true;
}
}
return{status:'stuck',work:w};
}
function M(q,c){
let l=q.length,k=c.length,m=new Float64Array(l);
if(!k)return m;
let Q=new Float64Array(l);
for(let i=0;i<l;i++)Q[i]=Math.min(.999,Math.max(.001,q[i]));
let f1=new Float64Array(l+1),f2=new Float64Array(l+1);
f1[0]=1;f2[0]=1;
for(let i=0;i<l;i++){f1[i+1]=f1[i]*Q[i];f2[i+1]=f2[i]*(1-Q[i]);}
let sE=new Float64Array(l+1);sE[l]=1;
for(let i=l-1;i>=0;i--)sE[i]=sE[i+1]*(1-Q[i]);
let W=l+1,f=new Float64Array((k+1)*W);
for(let i=0;i<=l;i++)f[i]=f2[i];
for(let j=1;j<=k;j++){
let n=c[j-1];
for(let i=1;i<=l;i++){
let v=f[j*W+i-1]*(1-Q[i-1]),s=i-n;
if(s>=0){
let b=f1[i]/f1[s];
if(j===1)v+=f[s]*b;
else if(s>=1)v+=f[(j-1)*W+s-1]*(1-Q[s-1])*b;
}
f[j*W+i]=v;
}
}
let Z=f[k*W+l];
if(!(Z>0)){m.fill(.5);return m;}
let W2=l+2,b=new Float64Array((k+1)*W2);
for(let i=0;i<=l;i++)b[k*W2+i]=sE[i];
for(let j=k-1;j>=0;j--){
let n=c[j];
for(let i=l-1;i>=0;i--){
let v=(1-Q[i])*b[j*W2+i+1],e=i+n;
if(e<=l){
let bl=f1[e]/f1[i];
if(j===k-1)v+=bl*b[k*W2+e];
else if(e<l)v+=bl*(1-Q[e])*b[(j+1)*W2+e+1];
}
b[j*W2+i]=v;
}
}
let d=new Float64Array(l+1);
for(let j=0;j<k;j++){
let n=c[j];
for(let s=0;s+n<=l;s++){
let e=s+n,bl=f1[e]/f1[s],x=j===0?f2[s]:s>=1?f[j*W+s-1]*(1-Q[s-1]):0,y=j===k-1?sE[e]:e<l?(1-Q[e])*b[(j+1)*W2+e+1]:0,w=x*bl*y;
if(w>0){d[s]+=w;d[e]-=w;}
}
}
let r=0;
for(let i=0;i<l;i++){
r+=d[i];
let A=r/Q[i],B=(Z-r)/(1-Q[i]),s=A+B;
m[i]=s>0?Math.min(1,Math.max(0,A/s)):.5;
}
return m;
}
function b(q,c,N){
let o=new Float64Array(N);
for(let i=0;i<N;i++){let a=q[i],d=c[i],f=a*d,e=(1-a)*(1-d);o[i]=f/(f+e);}
return o;
}
function B(p,g,q,c,n,t){
let{W:w,H:h,rows:R,cols:O}=p,pr=new Float64Array(Math.max(w,h)),s=0;
for(;s<n&&t.n>0;s++){
t.n--;
let sum=0,N=0;
for(let y=0;y<h;y++){
for(let x=0;x<w;x++)pr[x]=g[y*w+x]===F?.999:g[y*w+x]===E?.001:c[y*w+x];
let m=M(pr.subarray(0,w),R[y]);
for(let x=0;x<w;x++){let i=y*w+x,v=g[i]!==U?(g[i]===F?1:0):m[x];sum+=Math.abs(v-q[i]);N++;q[i]=.5*q[i]+.5*v;}
}
for(let x=0;x<w;x++){
for(let y=0;y<h;y++)pr[y]=g[y*w+x]===F?.999:g[y*w+x]===E?.001:q[y*w+x];
let m=M(pr.subarray(0,h),O[x]);
for(let y=0;y<h;y++){let i=y*w+x,v=g[i]!==U?(g[i]===F?1:0):m[y];sum+=Math.abs(v-c[i]);N++;c[i]=.5*c[i]+.5*v;}
}
if(sum/N<1e-5)break;
}
return s;
}
function D(p,g,o,bl,t){
t.n++;
if(t.n>t.c)return null;
let cell=-1;
for(let k=0;k<o.length;k++)if(g[o[k]]===U){cell=o[k];break;}
if(cell<0){let r=P(p,g,Infinity);return r.status==='solved'?g:null;}
let v=bl[cell]>=.5?[F,E]:[E,F];
for(let z of v){
let g2=g.slice();
g2[cell]=z;
let d=new Uint8Array(p.H),c=new Uint8Array(p.W);
d[(cell/p.W)|0]=1;c[cell%p.W]=1;
let r=P(p,g2,Infinity,d,c);
if(r.status==='contradiction')continue;
if(r.status==='solved')return g2;
let s=D(p,g2,o,bl,t);
if(s)return s;
if(t.n>t.c)return null;
}
return null;
}
function s(p){
let{W,H}=p,N=W*H,g=new Int8Array(N),r=P(p,g,Infinity);
if(r.status==='solved')return g;
let q=new Float64Array(N).fill(.5),c=new Float64Array(N).fill(.5),t={n:170};
B(p,g,q,c,85,t);
let b0=b(q,c,N),d=[];
for(let i=0;i<N;i++)if(g[i]===U)d.push([Math.abs(b0[i]-.5),i,b0[i]]);
d.sort((x,y)=>y[0]-x[0]||x[1]-y[1]);
let f=false,z=g.slice();
for(let[th,cap]of[[.49,1500],[.499,800]]){
let n=g.slice(),k=0;
while(k<d.length&&k<cap&&d[k][0]>th)k++;
for(let j=0;j<k;j++)g[d[j][1]]=d[j][2]>=.5?F:E;
r=P(p,g,Infinity);
if(r.status==='solved')return g;
if(r.status!=='contradiction'){f=true;break;}
g.set(n);
}
let pr=T(p,g,40000);
if(pr.status==='solved')return g;
if(pr.status==='contradiction'&&f)g.set(z);
q.fill(.5);c.fill(.5);
B(p,g,q,c,85,t);
let b1=b(q,c,N),o=[];
for(let i=0;i<N;i++)if(g[i]===U)o.push(i);
o.sort((x,y)=>Math.abs(b1[y]-.5)-Math.abs(b1[x]-.5)||x-y);
let u={n:0,c:3000},sol=D(p,g,o,b1,u);
return sol||g;
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(let id of readdirSync(I).sort()){
let l=readFileSync(join(I,id,'puzzle.txt'),'utf8').trim().split('\n'),[w,h]=l[0].split(' ').map(Number),n=(x)=>x.trim()==='0'?[]:x.trim().split(/\s+/).map(Number),p={W:w,H:h,rows:l.slice(1,1+h).map(n),cols:l.slice(1+h,1+h+w).map(n)},g=s(p),o=[];
for(let y=0;y<h;y++){let r='';for(let x=0;x<w;x++)r+=g[y*w+x]===F?'#':'.';o.push(r);}
mkdirSync(join(O,id),{recursive:true});
writeFileSync(join(O,id,'solution.txt'),o.join('\n')+'\n');
}
