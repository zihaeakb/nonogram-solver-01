import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const U=0,F=1,E=2;
let A=Math.abs,J=1/0,U8=Uint8Array,I8=Int8Array,I6=Int16Array,F6=Float64Array;
function L(n,c,o){
let l=n.length,k=c.length,pF=new I6(l+1),pE=pF.slice();
for(let i=0;i<l;i++){pF[i+1]=pF[i]+(n[i]==F);pE[i+1]=pE[i]+(n[i]==E);}
let a=(x,y)=>pF[y]-pF[x]===0,e=(x,y)=>pE[y]-pE[x]===0,W=l+1,f=new U8((k+1)*W);
for(let i=0;i<=l;i++)f[i]=+a(0,i);
for(let j=1;j<=k;j++){
let m=c[j-1];
for(let i=1;i<=l;i++){
let v=+(n[i-1]!==F&&f[j*W+i-1]),s=i-m;
if(!v&&s>=0&&e(s,i)){
if(j===1)v=+f[s];
else if(s>=1&&n[s-1]!==F)v=f[(j-1)*W+s-1];
}
f[j*W+i]=v;
}
}
if(!f[k*W+l])return false;
let W2=l+2,b=new U8((k+1)*W2);
for(let i=0;i<=l;i++)b[k*W2+i]=+a(i,l);
for(let j=k-1;j>=0;j--){
let m=c[j];
for(let i=l-1;i>=0;i--){
let v=+(n[i]!==F&&b[j*W2+i+1]),d=i+m;
if(!v&&d<=l&&e(i,d)){
if(j===k-1)v=+b[k*W2+d];
else if(d<l&&n[d]!==F)v=b[(j+1)*W2+d+1];
}
b[j*W2+i]=v;
}
}
let d=new I6(l+1);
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
if(h){h=false;for(let j=0;j<=k&&!h;j++)h=f[j*W+i]&&b[j*W2+i+1];}
if(!g&&!h)return false;
o[i]=g&&h?U:g?F:E;
}
return true;
}
function C(c){
let o=[],r=0;
for(let x of c)x===F?r++:r>0&&(o.push(r),r=0);
if(r>0)o.push(r);
return o;
}
function V(p,g){
let{W:w,H:h,rows:R,cols:O}=p,s=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
for(let y=0;y<h;y++)if(!s(C(g.slice(y*w,(y+1)*w)),R[y]))return false;
for(let x=0;x<w;x++){let c=[];for(let y=0;y<h;y++)c.push(g[y*w+x]);if(!s(C(c),O[x]))return false;}
return true;
}
function P(p,g,B,d,c){
let{W:w,H:h,rows:R,cols:O}=p,r=d||new U8(h).fill(1),t=c||new U8(w).fill(1),b=new I8(w),o=new I8(w),x=new I8(h),y=new I8(h),k=0;
for(let m=true;m;){
m=false;
for(let j=0;j<h;j++){
if(!r[j])continue;
r[j]=0;
for(let i=0;i<w;i++)b[i]=g[j*w+i];
if(!b.includes(U))continue;
if(++k>B)return{s:'t',w:k};
if(!L(b,R[j],o))return{s:'c',w:k};
for(let i=0;i<w;i++)if(o[i]!==b[i])g[j*w+i]=o[i],t[i]=1,m=true;
}
for(let i=0;i<w;i++){
if(!t[i])continue;
t[i]=0;
for(let j=0;j<h;j++)x[j]=g[j*w+i];
if(!x.includes(U))continue;
if(++k>B)return{s:'t',w:k};
if(!L(x,O[i],y))return{s:'c',w:k};
for(let j=0;j<h;j++)if(y[j]!==x[j])g[j*w+i]=y[j],r[j]=1,m=true;
}
}
if(g.includes(U))return{s:'t',w:k};
return{s:V(p,g)?'s':'c',w:k};
}
function T(p,g,B){
let w=0,r=P(p,g,B);
w+=r.w;
if(r.s!='t'||w>B)return{s:r.s,w};
let t=(cell,v,b)=>{
let q=g.slice();
q[cell]=v;
let d=new U8(p.H),c=new U8(p.W);
d[(cell/p.W)|0]=1;c[cell%p.W]=1;
let z=P(p,q,b,d,c);
return{g:q,s:z.s,w:z.w};
};
for(let m=true;m;){
m=false;
for(let cell=0;cell<g.length;cell++){
if(g[cell]!==U)continue;
let a=t(cell,F,B-w);
w+=a.w;
if(a.s=='s'){g.set(a.g);return{s:'s',w};}
let b=t(cell,E,B-w);
w+=b.w;
if(w>B)return{s:'t',w};
if(b.s=='s'&&a.s=='c'){g.set(b.g);return{s:'s',w};}
if(a.s=='c'&&b.s=='c')return{s:'c',w};
if(a.s=='c')g.set(b.g),m=true;
else if(b.s=='c')g.set(a.g),m=true;
}
}
return{s:'t',w};
}
function M(q,c,N){
let l=q.length,k=c.length,m=new F6(l);
if(!k)return m;
let Q=new F6(l);
for(let i=0;i<l;i++)Q[i]=q[i]<.001?.001:q[i]>.999?.999:q[i];
let f1=new F6(l+1),f2=f1.slice();
f1[0]=f2[0]=1;
for(let i=0;i<l;i++){f1[i+1]=f1[i]*Q[i];f2[i+1]=f2[i]*(1-Q[i]);}
let sE=new F6(l+1);sE[l]=1;
for(let i=l-1;i>=0;i--)sE[i]=sE[i+1]*(1-Q[i]);
let W=l+1,f=new F6((k+1)*W);
for(let i=0;i<=l;i++)f[i]=f2[i];
for(let j=1;j<=k;j++){
let n=c[j-1];
for(let i=1;i<=l;i++){
let v=f[j*W+i-1]*(1-Q[i-1]),s=i-n;
if(s>=0){
let b=f1[i]/f1[s];
v+=(j===1?f[s]:s>=1?f[(j-1)*W+s-1]*(1-Q[s-1]):0)*b;
}
f[j*W+i]=v;
}
}
let Z=f[k*W+l];
if(!(Z>0)){m.fill(.5);return m;}
let W2=l+2,b=new F6((k+1)*W2);
for(let i=0;i<=l;i++)b[k*W2+i]=sE[i];
for(let j=k-1;j>=0;j--){
let n=c[j];
for(let i=l-1;i>=0;i--){
let v=(1-Q[i])*b[j*W2+i+1],e=i+n;
if(e<=l){
let bl=f1[e]/f1[i];
v+=bl*(j===k-1?b[k*W2+e]:e<l?(1-Q[e])*b[(j+1)*W2+e+1]:0);
}
b[j*W2+i]=v;
}
}
let d=new F6(l+1);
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
m[i]=s>0?A/s<0?0:A/s>1?1:A/s:.5;
}
return m;
}
function b(q,c,N){
let o=new F6(N);
for(let i=0;i<N;i++){let a=q[i],d=c[i],f=a*d,e=(1-a)*(1-d);o[i]=f/(f+e);}
return o;
}
function B(p,g,q,c,n,t){
let{W:w,H:h,rows:R,cols:O}=p,pr=new F6(w>h?w:h),s=0;
for(;s<n&&t.n>0;s++){
t.n--;
let sum=0,N=0;
for(let y=0;y<h;y++){
for(let x=0;x<w;x++)pr[x]=g[y*w+x]===F?.999:g[y*w+x]===E?.001:c[y*w+x];
let m=M(pr.slice(0,w),R[y]);
for(let x=0;x<w;x++){let i=y*w+x,v=g[i]!==U?(g[i]===F?1:0):m[x];sum+=A(v-q[i]);N++;q[i]=.5*q[i]+.5*v;}
}
for(let x=0;x<w;x++){
for(let y=0;y<h;y++)pr[y]=g[y*w+x]===F?.999:g[y*w+x]===E?.001:q[y*w+x];
let m=M(pr.slice(0,h),O[x]);
for(let y=0;y<h;y++){let i=y*w+x,v=g[i]!==U?(g[i]===F?1:0):m[y];sum+=A(v-c[i]);N++;c[i]=.5*c[i]+.5*v;}
}
if(sum/N<1e-5)break;
}
return s;
}
function D(p,g,o,bl,t){
t.n++;
if(t.n>t.c)return null;
let cell=o.find(i=>g[i]===U)??-1;
if(cell<0){let r=P(p,g,J);return r.s=='s'?g:null;}
let v=bl[cell]>=.5?[F,E]:[E,F];
for(let z of v){
let g2=g.slice();
g2[cell]=z;
let d=new U8(p.H),c=new U8(p.W);
d[(cell/p.W)|0]=1;c[cell%p.W]=1;
let r=P(p,g2,J,d,c);
if(r.s=='c')continue;
if(r.s=='s')return g2;
let s=D(p,g2,o,bl,t);
if(s)return s;
if(t.n>t.c)return null;
}
return null;
}
function s(p){
let{W,H}=p,N=W*H,g=new I8(N),r=P(p,g,J);
if(r.s=='s')return g;
let q=new F6(N).fill(.5),c=q.slice(),t={n:170};
B(p,g,q,c,85,t);
let b0=b(q,c,N),d=[];
for(let i=0;i<N;i++)if(g[i]===U)d.push([A(b0[i]-.5),i,b0[i]]);
d.sort((x,y)=>y[0]-x[0]||x[1]-y[1]);
let f=false,z=g.slice();
for(let[th,cap]of[[.49,1500],[.499,800]]){
let n=g.slice(),k=0;
while(k<d.length&&k<cap&&d[k][0]>th)k++;
for(let j=0;j<k;j++)g[d[j][1]]=d[j][2]>=.5?F:E;
r=P(p,g,J);
if(r.s=='s')return g;
if(r.s!='c'){f=true;break;}
g.set(n);
}
let pr=T(p,g,4e4);
if(pr.s=='s')return g;
if(pr.s=='c'&&f)g.set(z);
q.fill(.5),c.fill(.5);
B(p,g,q,c,85,t);
let b1=b(q,c,N),o=[];
for(let i=0;i<N;i++)if(g[i]===U)o.push(i);
o.sort((x,y)=>A(b1[y]-.5)-A(b1[x]-.5)||x-y);
let u={n:0,c:3e3},sol=D(p,g,o,b1,u);
return sol||g;
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(let id of readdirSync(I).sort()){
let l=readFileSync(`${I}/${id}/puzzle.txt`,'utf8').trim().split('\n'),[w,h]=l[0].split(' ').map(Number),n=x=>(x=x.trim())==0?[]:x.split(' ').map(Number),p={W:w,H:h,rows:l.slice(1,1+h).map(n),cols:l.slice(1+h,1+h+w).map(n)},g=s(p),o=[];
for(let y=0;y<h;y++){let r='';for(let x=0;x<w;x++)r+=g[y*w+x]===F?'#':'.';o.push(r);}
mkdirSync(`${O}/${id}`,{recursive:true});
writeFileSync(`${O}/${id}/solution.txt`,o.join('\n')+'\n');
}
