# C698 · Doppia tripla P: parametrizzazione esatta dell'unica retta nulla skew

Ipotizzo C636 con immagine raw U=V di dim4 e `rank(b_i|K)=1`. Sia k∈K la retta comune delle tre b_i, e (p+μ,q−λμ) l'immagine raw di k: p,q a media zero, λ=Γ₁/Γ₂, e μ misurato nel primo blocco. Coefficienti su C; `Γ₁+Γ₂=2`. Se p=q=0, allora λ=1, per il cubico su k. Altrimenti la normale di U dentro l'iperpiano raw è Ω(k,·)=(Γ₁ Jp,Γ₂ Jq)/3 (a segno comune), con `Jp=(p_{i−1}−p_{i+1})_i` e due autovalori opposti κ,−κ, κ²=−3. C695 dà Ω(k,U)=0. È una normale nonzero perché p o q nonzero.

Poiché aventi a_i(k)=b_i(k)=0, tutte le ordinarie P muoiono su k²×V. Le Q muoiono unitamente al cubo. La vera traccia su k²×V è zero (sl₂). Il funzionale raw `C(k,k,z)` deve quindi stare nello span composto dalla normale Ω(k,·) e dalla normale pesata dell'iperpiano raw. Tolti i pesi Γ_j/3, la media della derivata in un blocco con media m e vettore centrato v è m²+σ₂(v)/3; la parte a media zero è `v_i²−(Σ v_j²)/3−m v_i`. Deve valere la stessa media in entrambi i blocchi.

Sia e_+ il vettore Fourier di autovalore κ e e_- quello di −κ, entrambi con prima coordinata 1. Scrivo v=a e_++b e_-; allora v² centrato è `b² e_++a² e_-`, e σ₂(v)/3=−ab. Esiste quindi **uno stesso t** (normale divisa per κ) tale che, in ciascun blocco,

```
b²=(m+t)a,   a²=(m−t)b,    m=μ oppure m=−λμ.
```

Un blocco nonzero implica a,b≠0, con `ab=m²−t²`, `a³=(m−t)²(m+t)`, `b³=(m+t)²(m−t)`. Quindi, date μ,t,λ, al più tre scelte in ciascun blocco nonzero (mai una sola coordinata Fourier). A blocco zero si impone invece m²=t² per l'uguaglianza delle medie col blocco nonzero. L'analisi non divide per μ,t, quindi include t=0 e μ=0. In tutti questi casi, la forma H sul vettore k ha valore

```
H(k,k)=Γ₁(μ²−a₁b₁)+Γ₂((λμ)²−a₂b₂)=2t².
```

Dunque la proiezione r∈sl₂ di k ha autovalori **±t**, inclusa la carta nilpotente t=0. Questa semplificazione ricostruisce l'unico asse nullo skew e il suo spettro fisico con due soli parametri proiettivi continui (λ e μ:t), più una scelta finita di radici cubiche. Non basta per scegliere l'altra retta di K e gli elementi della formula; nessuna chiusura del rango22 seguito.
