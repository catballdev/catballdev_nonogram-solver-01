import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';

// 格值：零為未知，一為空白，二為填滿。
type 棋盤 = Uint8Array;

function 求解(寬: number, 高: number, 提示: number[][]): 棋盤 {
  const 邊 = Math.max(寬, 高), 面積 = 寬 * 高;
  const 線 = 提示.map((段, 編號) => {
    const 橫 = 編號 < 高, 長 = 橫 ? 寬 : 高;
    const 格號 = Array.from({length: 長}, (_, i) => 橫 ? 編號 * 寬 + i : i * 寬 + 編號 - 高);
    const 起點 = [0];
    段.forEach((長度, j) => 起點.push(起點[j] + 長度 + Number(j + 1 < 段.length)));
    return {段, 起點, 格號, 餘: 長 - 起點[段.length]};
  });
  let 限額 = 18 * 面積;
  let 工作 = 0, 最少 = 面積, 最佳 = new Uint8Array(面積);
  const 截止 = Symbol(), 完成 = Symbol();
  const 前 = new Uint8Array((邊 + 1) ** 2), 後 = 前.slice();
  const 格 = new Uint8Array(邊 + 1), 連長 = 格.slice(), 可白 = 格.slice();
  const 覆蓋差 = new Int16Array(邊 + 1);

  // 每條路徑由兩種邊組成：消耗一個額外空格，或放下一段連同必要分隔。
  // 狀態 (j,s) 的實際位置為起點[j]+s；故只需處理「餘+1」欄。
  function 行解(盤: 棋盤, 號: number, 排入: (i: number) => void) {
    if (工作 >= 限額) throw 截止;
    工作++;
    const {段, 起點, 格號, 餘} = 線[號], n = 格號.length, k = 段.length, 跨 = 餘 + 1;
    if (餘 < 0) return false;
    連長[n] = 0;
    for (let p = n - 1; p >= 0; p--) {
      格[p] = 盤[格號[p]];
      連長[p] = 格[p] === 1 ? 0 : 1 + 連長[p + 1];
    }
    前.fill(0, 0, 跨 * (k + 1)); 前[0] = 1;
    for (let j = 0; j <= k; j++) {
      const d = 段[j], 隔 = j + 1 < k;
      for (let s = 0, t = j * 跨, p = 起點[j]; s <= 餘; s++, t++, p++) {
        if (!前[t]) continue;
        if (s < 餘 && 格[p] !== 2) 前[t + 1] = 1;
        if (j < k && 連長[p] >= d && (!隔 || 格[p + d] !== 2)) 前[t + 跨] = 1;
      }
    }
    const 終點 = (k + 1) * 跨 - 1;
    if (!前[終點]) return false;
    後.fill(0, 0, 終點 + 1); 後[終點] = 1;
    覆蓋差.fill(0); 可白.fill(0);
    for (let j = k; j >= 0; j--) {
      const d = 段[j], 隔 = j + 1 < k;
      for (let s = 餘, t = j * 跨 + s, p = 起點[j] + s; s >= 0; s--, t--, p--) {
        if (!前[t]) continue;
        if (s < 餘 && 後[t + 1] && 格[p] !== 2) 後[t] = 可白[p] = 1;
        if (j < k && 後[t + 跨] && 連長[p] >= d && (!隔 || 格[p + d] !== 2)) {
          後[t] = 1; 覆蓋差[p]++; 覆蓋差[p + d]--;
          if (隔) 可白[p + d] = 1;
        }
      }
    }
    for (let p = 0, 層 = 0; p < n; p++) {
      層 += 覆蓋差[p];
      if (格[p] || (層 && 可白[p])) continue;
      盤[格號[p]] = 層 ? 2 : 1;
      排入(號 < 高 ? 高 + p : p);
    }
    return true;
  }

  function 傳播(盤: 棋盤, 待辦: number[]) {
    const 在列 = new Uint8Array(線.length);
    const 列: number[] = [];
    const 排入 = (i: number) => { if (!在列[i]) { 在列[i] = 1; 列.push(i); } };
    待辦.forEach(排入);
    for (let h = 0; h < 列.length; h++) {
      const i = 列[h]; 在列[i] = 0;
      if (!行解(盤, i, 排入)) return false;
    }
    let 未知 = 0;
    for (let i = 0; i < 面積; i++) if (!盤[i]) 未知++;
    if (未知 < 最少) { 最少 = 未知; 最佳 = 盤.slice(); }
    if (!未知) throw 完成;
    return true;
  }

  const 交線 = (p: number) => [Math.floor(p / 寬), 高 + p % 寬];
  function 學習(盤:棋盤) {
    if(盤.reduce((n,v)=>n+Number(!v),0)>900) return;
    const 子句:number[][]=[], 監:number[][]=[[],[]], 初:number[]=[];
    let 量=0;
    const 變=()=>{監.push([],[]);return ++量;};
    const 格變=Int32Array.from(盤,v=>v?0:變());
    const 槽=(v:number)=>2*Math.abs(v)+Number(v<0);
    function 加(c:number[]) {
      const h=子句.length; 子句.push(c);
      if(c.length===1) 初.push(c[0]);
      else {監[槽(c[0])].push(h);監[槽(c[1])].push(h);}
      return h;
    }
    for(const {格號,段} of 線) {
      if(格號.every(i=>盤[i])) continue;
      const a:number[]=[],b:number[]=[]; let s=0;a[0]=0;
      for(let j=0;j<段.length;j++) { for(let z=段[j];z;z--){b[s]=s+1;s++;} if(j+1<段.length){a[s]=s+1;s++;} a[s]=s; }
      const m=s+1,n=格號.length,F=new Uint8Array((n+1)*m),B=F.slice(),V=new Int32Array(F.length);F[0]=B[n*m+s]=1;
      for(let i=0;i<n;i++) for(let h=0;h<m;h++) if(F[i*m+h]) {
        if(盤[格號[i]]!==2 && a[h]!==undefined) F[(i+1)*m+a[h]]=1;
        if(盤[格號[i]]!==1 && b[h]!==undefined) F[(i+1)*m+b[h]]=1;
      }
      for(let i=n-1;i>=0;i--) for(let h=0;h<m;h++) {
        const t=(i+1)*m,v=盤[格號[i]];
        B[i*m+h]=Number(!!((v!==2&&B[t+a[h]])||(v!==1&&B[t+b[h]])));
      }
      for(let i=0;i<=n;i++) {
        const 域:number[]=[];
        for(let h=0;h<m;h++) if(F[i*m+h]&&B[i*m+h]) 域.push(V[i*m+h]=變());
        if(!域.length) return; 加(域);
        // 依序編碼「最多一個位置」，避免兩兩互斥造成平方增長。
        let 上=0; for(let j=0;j<域.length-1;j++) {const t=變(); 加([-域[j],t]); if(上){加([-上,t]);加([-上,-域[j]]);} 上=t;}
        if(上) 加([-上,-域[域.length-1]]);
      }
      for(let i=0;i<n;i++) for(let h=0;h<m;h++) if(V[i*m+h]) for(let c=0;c<2;c++) {
        const q=格號[i]; if(盤[q] && 盤[q]!==1+c) continue;
        const 句=[-V[i*m+h]]; if(格變[q]) 句.push(c?-格變[q]:格變[q]);
        const z=V[(i+1)*m+(c?b[h]:a[h])]; if(z) 句.push(z); 加(句);
      }
    }
    const 值=new Int8Array(量+1),層=new Int32Array(量+1),因=層.slice(),活=new Float64Array(量+1),記=new Uint8Array(量+1);
    const 棧:number[]=[],界:number[]=[]; let 讀=0,次=0,增=1;
    const 判=(v:number)=>值[Math.abs(v)]*Math.sign(v);
    const 設=(v:number,h:number)=>{const a=Math.abs(v);值[a]=Math.sign(v);層[a]=界.length;因[a]=h;棧.push(v);};
    for(const v of 初) {if(判(v)<0)return;if(!判(v))設(v,-1);}
    const 格數=格變.reduce((n,v)=>Math.max(n,v),0),相=new Int8Array(量+1).fill(-1);
    格變.forEach((v,i)=>{if(v) 相[v]=最佳[i]===2?1:-1;});
    for(;;) {
      let 衝=-1;
      while(讀<棧.length && 衝<0) {
        const 假=-棧[讀++],列=監[槽(假)];
        for(let j=0;j<列.length;) {
          if((++次&63)===0 && ++工作>=限額) throw 截止;
          const h=列[j],c=子句[h]; if(c[1]!==假){c[0]=c[1];c[1]=假;}
          const 另=c[0]; if(判(另)>0){j++;continue;}
          let k=2;while(k<c.length&&判(c[k])<0)k++;
          if(k<c.length){const v=c[k];c[k]=假;c[1]=v;監[槽(v)].push(h);列[j]=列[列.length-1];列.pop();continue;}
          if(判(另)<0){衝=h;break;} 設(另,h);j++;
        }
      }
      if(衝>=0) {
        if(!界.length)return;
        const 學=[0];let 待=0,i=棧.length-1,v=0,h=衝;
        do {
          for(const q of 子句[h]) {const a=Math.abs(q);if(a===Math.abs(v)||記[a]||!層[a])continue;記[a]=1;活[a]+=增;if(層[a]===界.length)待++;else 學.push(q);}
          while(!記[Math.abs(棧[i])])i--; v=棧[i--];記[Math.abs(v)]=0;h=因[Math.abs(v)];
        } while(--待);
        學[0]=-v;let 退=0;
        for(let k=1;k<學.length;k++){const a=Math.abs(學[k]);記[a]=0;if(層[a]>退){退=層[a];[學[1],學[k]]=[學[k],學[1]];}}
        while(棧.length>界[退]){const a=Math.abs(棧.pop()!);相[a]=值[a];值[a]=0;}
        界.length=退;讀=棧.length;設(學[0],加(學));增*=1.03;if(增>1e30){增*=1e-30;for(let a=1;a<=量;a++)活[a]*=1e-30;}
      } else {
        let p=0;for(let a=1;a<=格數;a++) if(!值[a]&&(!p||活[a]>活[p]))p=a;
        if(!p){const 解=盤.map((v,i)=>v||1+Number(值[格變[i]]>0));傳播(解,線.map((_,i)=>i));return;}
        界.push(棧.length);設(相[p]*p,-1);
      }
    }
  }
  // 放開殘餘未知區附近的假設，讓矛盾的候選盤有機會改正前段的決策。
  function 修復(根:棋盤, 半徑:number) {
    const 盤=最佳.slice(), 舊=最佳;
    let 左=寬,右=-1,頂=高,底=-1;
    for(let i=0;i<面積;i++) if(!舊[i]) { const x=i%寬,y=Math.floor(i/寬); 左=Math.min(左,x);右=Math.max(右,x);頂=Math.min(頂,y);底=Math.max(底,y); }
    for(let b=Math.max(0,頂-半徑);b<=Math.min(高-1,底+半徑);b++)
      for(let a=Math.max(0,左-半徑);a<=Math.min(寬-1,右+半徑);a++) 盤[b*寬+a]=根[b*寬+a];
    if(傳播(盤,線.map((_,i)=>i))) {
      學習(盤);
    }
  }
  // 用帶權路徑總和估計橫直線之間的相容性。估計值只用於構造候選盤。
  function 候選(底: 棋盤, 反: boolean) {
    let 盤 = 底.slice();
    const 訊 = [new Float64Array(面積), new Float64Array(面積)];
    const f = new Float64Array((邊+1)**2), g = f.slice(), 款 = f.slice();
    const 積 = new Float64Array(邊+1), 填 = 積.slice(), 留 = 積.slice();
    const 撤回:棋盤[]=[];
    for (let 輪 = 0; 輪<180; 輪++) {
      for (let h=0; h<線.length; h++) {
        const l=反 ? 線.length-1-h : h;
        if (++工作 > 限額) throw 截止;
        const {格號,段,起點,餘} = 線[l], n = 格號.length,k=段.length,m=餘+1,終=(k+1)*m-1;
        const d = Number(l >= 高), 入 = 訊[1-d], 出 = 訊[d];
        連長[n]=0; 積[n]=1; let 活格=0;
        for(let p=n-1;p>=0;p--) {
          const i=格號[p]; 格[p]=盤[i]; 連長[p]=格[p]===1?0:1+連長[p+1];
          if(!格[p]) 活格++;
          積[p]=積[p+1]*(格[p]?1:Math.exp(入[i]));
        }
        if(!活格) continue;
        f.fill(0,0,終+1); f[0]=1; g[終]=1; 填.fill(0); 留.fill(0);
        for(let j=0;j<=k;j++) for(let s=0,t=j*m,p=起點[j];s<m;s++,t++,p++) {
          if(!f[t]) continue;
          if(s<餘 && 格[p]!==2) f[t+1]+=f[t];
          if(j<k) {
            const e=p+段[j];
            款[t]=連長[p]>=段[j] && (j+1===k || 格[e]!==2)?積[p]/積[e]:0;
            f[t+m]+=f[t]*款[t];
          }
        }
        if(!f[終]) return;
        for(let j=k;j>=0;j--) for(let s=餘,t=j*m+s,p=起點[j]+s;s>=0;s--,t--,p--) {
          if(t===終) continue;
          if(!f[t]) { g[t]=0; continue; }
          const u=s<餘 && 格[p]!==2?g[t+1]:0, h=j<k?g[t+m]*款[t]:0;
          g[t]=u+h; 留[p]+=f[t]*u;
          if(h) {
            const 值=f[t]*h,e=p+段[j]; for(let z=p;z<e;z++) 填[z]+=值;
            if(j+1<k) 留[e]+=值;
          }
        }
        for(let p=0;p<n;p++) if(!格[p]) {
          const q=格號[p], 勢=Math.max(-9,Math.min(9,Math.log(填[p]/留[p])-入[q]));
          出[q]=反 ? 0.35*出[q]+0.65*勢 : 0.55*出[q]+0.45*勢;
        }
      }
      if(輪%5!==4) continue;
      const 序:number[]=[];
      const 信=(i:number)=>訊[0][i]+訊[1][i];
      for(let i=0;i<面積;i++) if(!盤[i]) 序.push(i);
      if(序.length<=850 && (!撤回.length || 輪%15===14)) 撤回.push(盤);
      序.sort((a,b)=>Math.abs(信(b))-Math.abs(信(a)) || a-b);
      const 試=盤.slice(), 改:number[]=[];
      for(const i of 序) {
        if(Math.abs(信(i))<16 || 改.length>250) break;
        試[i]=信(i)>0?2:1; 改.push(...交線(i));
      }
      if(改.length && 傳播(試,改)) { 盤=試; continue; }
      if(輪<24 && !改.length) continue;
      const p=序[0], v=信(p)>0?2:1;
      const 子=試填(盤,p,v) ?? 試填(盤,p,3-v);
      if(!子) break;
      盤=子;
      if(序.length<500) break;
    }
    if(盤.reduce((n,v)=>n+Number(!v),0)<=900) {
      學習(盤);
      for(let j=撤回.length-1;j>=0;j--) 學習(撤回[j]);
    } else 搜尋(盤);
  }
  function 試填(底: 棋盤, p: number, v: number) {
    const 盤 = 底.slice(); 盤[p] = v;
    return 傳播(盤, 交線(p)) ? 盤 : null;
  }
  function 搜尋(盤: 棋盤) {
    let 有變: boolean;
    do {
      有變 = false;
      const 序: number[] = [], 權 = new Int32Array(面積);
      for (const {格號} of 線) {
        let 左 = true, 右 = true;
        for (let j = 0; j < 格號.length; j++) {
          const a = 格號[j], b = 格號[格號.length - 1 - j];
          if (!盤[a] && 左) { 權[a] += 100; 左 = false; }
          if (!盤[b] && 右) { 權[b] += 100; 右 = false; }
          if (!盤[a] && (!j || 盤[格號[j - 1]])) 權[a] += 8;
          if (!盤[b] && (!j || 盤[格號[格號.length - j]])) 權[b] += 8;
        }
      }
      for (let i = 0; i < 面積; i++) if (!盤[i]) 序.push(i);
      序.sort((a,b) => 權[b] - 權[a] || a-b);
      let 進展 = 0;
      let 已試 = 0;
      for (const p of 序) {
        if (進展 >= 3 && 權[p] < 200) break;
        if (盤[p]) continue;
        if (++已試 > 12) break;
        const 黑 = 試填(盤, p, 2), 白 = 試填(盤, p, 1);
        if (!黑 || !白) {
          const 留 = 黑 ?? 白;
          if (!留) return;
          盤 = 留; 有變 = true; 進展++;
        } else {
          const 改: number[] = [];
          for (const i of 序) if (!盤[i] && 黑[i] && 黑[i] === 白[i]) {
            盤[i] = 黑[i]; 改.push(...交線(i));
          }
          if (改.length) {
            有變 = true; 進展++;
            if (!傳播(盤, 改)) return;
          }
        }
      }
    } while (有變);
    let 選 = -1, 門檻 = 邊 + 1;
    for (const {格號} of 線) {
      let 數 = 0, 首 = -1;
      for (const i of 格號) if (!盤[i]) { if (!數) 首 = i; 數++; }
      if (數 && 數 < 門檻) { 門檻 = 數; 選 = 首; }
    }
    for (const 值 of [2, 1]) {
      const 子 = 試填(盤, 選, 值);
      if (子) 搜尋(子);
    }
  }
  try {
    const 根 = 最佳.slice();
    if (傳播(根, 線.map((_, i) => i))) {
      if (最少 > 100) {
        const 總額=限額; 限額=Math.floor(總額*0.55);
        try { 候選(根,false); } catch (訊號) { if(訊號!==截止) throw 訊號; }
        if(最少<800) for(const 距 of [3,9,16]) {
          限額=Math.min(總額,工作+Math.floor(總額*0.14));
          try { 修復(根,距); } catch(訊號) { if(訊號!==截止) throw 訊號; }
        }
        限額=總額; 候選(根,true);
      }
      搜尋(根);
    }
  } catch (訊號) {
    if (訊號 !== 完成 && 訊號 !== 截止) throw 訊號;
  }
  return 最佳;
}

const 來源 = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const 目的 = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (let 序 = 1; 序 <= 10; 序++) {
  const 名 = 'i' + String(序).padStart(3, '0');
  let 答 = '.\n';
  try {
    const 行 = readFileSync(`${來源}/${名}/puzzle.txt`, 'utf8').trim().split(/\r?\n/);
    const [寬, 高] = 行.shift()!.trim().split(/\s+/).map(Number);
    if (![寬, 高].every(n => Number.isInteger(n) && n > 0 && n <= 70)) throw Error('尺寸不符');
    答 = ('.'.repeat(寬) + '\n').repeat(高);
    const 提示 = 行.map(s => s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
    if (提示.length !== 寬 + 高 || 提示.some(a => a.some(v => !Number.isInteger(v) || v < 1))) throw Error('提示不符');
    const 格 = 求解(寬, 高, 提示);
    let 文 = '';
    格.forEach((v, i) => { 文 += v === 2 ? '#' : '.'; if ((i + 1) % 寬 === 0) 文 += '\n'; });
    答 = 文;
  } catch { console.error(`${名}：題目異常，採用備用網格。`); }
  try {
    mkdirSync(`${目的}/${名}`, {recursive: true});
    writeFileSync(`${目的}/${名}/solution.txt`, 答);
  } catch { console.error(`${名}：無法寫入答案。`); }
}
