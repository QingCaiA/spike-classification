// Optional deterministic reconstruction. The Lean proofs use only the generated data.
// Along a branch every edge (i,j,w) asserts x[j] >= x[i] + w.
// Consecutive steps of size L need no branch references.
function check(L,n,h,M,affine) {
 let N=M+1, S=2*n-L-1, nodes=0,depth=0,loops=0;
 let idx=0;let pl=Array.from({length:N},(_,i)=>[])
 for(let i=1;i<N;++i)pl[i-1].push([i,L,null])
 function solve(x,ways,d){
  if(++nodes>1e6)throw Error("cap")
  depth=Math.max(depth,d)
  let st=[...x.keys()]
  for(let k=0;k<st.length;++k){
   ++loops;let i=st[k]
   for(let [j,w,id] of pl[i]){
    let t=x[i]+w;if(t>x[j]){

     let chain=id?[id,ways[i]]:ways[i]
     let cyc=false
     if(affine && id){
      for(let u=ways[i];u;u=u[1]) if(u[0]===id){cyc=true;break}
     }
     if(cyc||t>j*h){
      let arr=[]
      for(;chain;chain=chain[1]){
       if(cyc && arr.length && chain[0]===id) break
       arr.push(chain[0])
      }
      return {cyc,end:j,path:arr.reverse(),uses:new Set(arr.map(a=>Math.abs(a)))}
     }
     ways[j]=chain
     st.push(j);x[j]=t
    }
   }
  }
  for(let j=1;j<N;j++){
   for(let i=j-1;i>=0;--i){
    let z=x[j]-x[i];if(z>S)break
    let a=z===S?S:n-L, b=z===S?S:n-1
    if(z<a||z>b)continue

    let id=++idx;
    pl[i].push([j,b+1,id])
    let l=solve(x.slice(),ways.slice(),d+1)
    pl[i].pop()
    if(!l.uses.has(id))return l
    pl[j].push([i,1-a,-id])
    let r=solve(x,ways,d+1)
    pl[j].pop()
    if(!r.uses.has(id))return r
    let uses=new Set([...l.uses,...r.uses]);uses.delete(id)
    delete l.uses;delete r.uses
    return {i,j,iso:z===S,id,l,r,uses}
   }
  }
  throw Error("invalid")
 }
 let count=0,bsize=0,mdepth=0,weights=0
 function visit(r,d){
  ++count;mdepth=Math.max(mdepth,d)
  if(r.path){
   bsize+=r.path.length
   weights+=new Set(r.path).size
   return
  }
  visit(r.l,d+1);visit(r.r,d+1)
 }
 let t=solve(Array(N).fill(0),Array(N).fill(null),0)
 visit(t,0)
 console.log(L,n,h,M,nodes,count,mdepth,bsize,weights)
 return t
}


// Internal fields encode indices, interval choice and right-child bit offset.
// Paths use nine-bit references into the stack of 36-bit weighted edges.
function encode(t,stack,history,L,n,affine){
 t.hist=history
 if(t.path){
   let w=0n
   for(let k of t.path.slice().reverse()){
     let off=stack.length-1-stack.indexOf(k)
     if(off>=stack.length||off>=512) throw Error('reference')
     w=w*512n+BigInt(off)
   }
   t.w=BigInt(affine ? t.path.length*256+(t.cyc?t.end:0) : t.path.length)+(w<<37n); t.size=37+9*t.path.length;t.dep=1
 }else{
   let {i,j,iso,id,l,r}=t
   let u=iso?2*n-L:n,v=iso?2*n-L-2:n-L-1
   stack.push(id)
   encode(l,stack,(history<<36n)+BigInt(i+256*j+65536*u),L,n,affine)
   stack.pop()
   stack.push(-id)
   encode(r,stack,(history<<36n)+BigInt(j+256*i+67108864*v),L,n,affine)
   stack.pop()
   t.dep=1+Math.max(l.dep,r.dep)
   t.size=37+l.size+r.size
   if(t.size<=cap)t.w=BigInt(i+256*j+65536*Number(iso)+131072*(37+l.size))+(l.w<<37n)+(r.w<<BigInt(37+l.size))
 }
}
function generate(L,n,h,M,affine=false){
 // The sample at s=100 only selects splits. Lean checks constants and slopes.
 let t=affine ? check(14031,70161,17239,M,true) : check(L,n,h,M,false)
 encode(t,[],0n,L,n,affine)
 let space=affine?'Spike.Line':'Spike.Trace', mod=affine?'Line':'Checker'
 let out='import Solution.'+mod+'\n\nnamespace '+space+'\n\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n\n'
 let count=0
 const hex=z=>'0x'+z.toString(16)
 function make(z){
   let body
   if(z.w!==undefined)body='verify '+z.dep+' '+hex(z.w)+' (by decide +kernel)'
   else {
    let a=make(z.l),b=make(z.r)
    body='fork '+z.i+' '+z.j+' '+Number(z.iso)+' (by decide) '+a+' '+b
   }
   const name=z===t?'cert_'+L+'_'+n:'node'+(++count)
   out+=(z===t?'':'private ')+'theorem '+name+' : Bad '+(affine?[M,hex(z.hist)]:[L,n,h,M,hex(z.hist)]).join(' ')+' :=\n  '+body+'\n\n'
   return name
 }
 make(t)
 out+='end '+space+'\n'
 writeFileSync('Solution/'+(affine?'AllQ4':'C'+L+'_'+n)+'.lean',out)
}
import {writeFileSync} from 'node:fs'
const cap=20000
for(const row of [[5,10,9,20],[5,17,8,20],[7,14,13,1],[7,23,11,9],[7,32,10,8],[7,41,10,22],[9,18,17,1],[9,29,14,11],[9,40,13,17],[9,51,12,11],[9,62,12,23],[9,73,12,40],[11,22,21,1],[11,35,17,13],[11,48,15,8],[11,61,15,30],[11,74,14,14],[11,87,14,28],[11,100,14,40],[11,113,14,130],[31,161,39,24],[49,200,65,40]]) generate(...row)
generate(31,161,39,100,true)
