# Sharp randomized comparison complexity for homogeneous repetition profiles

Candidate theorem, 29 December 2026. Pure abstract duplicate-key detection in unsorted lists by ordinal comparison; no hashing, integer packing, arithmetic on keys, cryptographic application, or hardware performance claim.

## 1. Statement and scope

Input: n named positions, with values in an ordered universe admitting at least n distinct keys. The only operation on key values is ternary comparison. An algorithm must always be correct on every input (including all-distinct lists), and return an actual equal pair or report none. Its cost is the number of comparisons. Randomized exact algorithms may use free independent randomness and unlimited other computation. Define the universal, profile-specific optimum as the infimum over these algorithms of the maximum expected cost over lists having d distinct repeated key values, each occurring s times, and n-ds singleton values, where d>=1, s>=2 and ds<=n. The key order and position permutation are both adversarial. The infimum permits tailoring the algorithm's parameters to the profile; that does not relax its correctness outside that profile.

**Theorem.** Uniformly in all n,d,s in this range, the optimum is
```
Theta( t sqrt(log(2+q) log(2+t)) ),
t = n/(s sqrt(d)),   q = n/(ds).
```
The constants are absolute. Logs can have any fixed base. In particular with s=2 and d proportional to n, the optimum is Theta(sqrt(n log n)), not Theta(sqrt(n) log n) (sorting a birthday-sized sample). For sparse pair repeats d<=sqrt(n), it is Theta((n/sqrt(d)) log n). The interpolation between these regimes is sharp even if the algorithm knows the parameters. The theorem is not a claim about simultaneously universal optimal algorithms for all nonhomogeneous profiles, or about deterministic/word-RAM/hashing models.

Prior scope: van der Hoog, Rotenberg and Rutschmann, ESA 2026, “Tight Better-Than-Worst-Case Bounds for Element Distinctness and Set Intersection”, [paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.101/LIPIcs.ESA.2026.101.html), [arXiv 2511.02954](https://arxiv.org/abs/2511.02954), §2 explicitly distinguishes randomized from its deterministic model. Jacob, MFCS 2007, [DOI](https://doi.org/10.1007/978-3-540-74456-6_62), [technical report](https://doi.org/10.3929/ethz-a-006783435), proves the sharp one-duplicate comparison success/time law, including a rank-concentrated sample-selection algorithm in §2.1 and adjacent-rank comparison analysis. We credit that precursor. Its single-pair success law and a union bound yield the dense pair lower of this theorem's extreme regime, but do not give the new density-dependent factor across heterogeneous rank locations of repeated classes, or its matching profile-tailored rank-window algorithm. This paper uses only abstract comparison list detection. No cryptographic inference or application is considered. Direct current arXiv/2025–26 searches found no equal-scope homogeneous randomized profile theorem.

Proof is self-contained; comparison-tree entropy bounds below use elementary matching/forest counts.

## 2. Upper bound: two-resource rank windows

Use base-2 logs and let Lq=log(2+q), Lt=log(2+t), lambda=Lt/Lq. Rounding constants have no effect. Fix sufficiently large absolute constants K,C (for instance K=16 and C=10000 suffice for the estimates below). Independently sample r indices uniformly without replacement, where

```
r = min(n, max(8, ceil(K t sqrt(lambda)))).
w = ceil(q).
alpha = r s/n.
ell = min(r, ceil(C (1+1/alpha))).
```

For n<8 sort directly. View the r sampled elements in increasing order, breaking ties by their position identifiers for the proof, and choose w independent uniformly random start ranks on the cyclic sample order. In each window select ell consecutive ranks. Use deterministic multiselection to isolate all window endpoints, then sort each window and compare consecutive elements. In an implementation, any equality found at any comparison returns a witness immediately; otherwise the strict order is exactly the order obtained by splitting ties into the fixed increasing identifier order. Wrapped windows have two rank intervals and are sorted together. The w intervals may overlap; duplicate reads are harmless and included in the cost. All endpoints are determined before any comparison occurs.

Deterministic multiselection of O(w) cut ranks costs O(r log(2+w)) comparisons: recursively find a middle desired rank by worst-case linear comparison selection, partition the subproblem, and recurse on the two halves of the target-rank list. At each depth the disjoint subproblems have total size at most r, and the target count halves. Endpoints equal to 0 or r require no selection; coincident endpoints are deduplicated. Sorting windows costs O(w ell log(2+r)).

The parameters satisfy, with absolute constants,
```
r >= t,  r = O(t sqrt(lambda)),  alpha=O(1),
ell <= O(1+1/alpha), alpha ell=O(1),
w ell/r = O(1),  alpha ell >= 1.
```
Indeed t=q sqrt(d), lambda=O(1+log(2+d)/log(2+q))=O(d), so alpha <= O(s/n+t s sqrt(lambda)/n)=O(1). Since w=Theta(q), the bound w ell/r follows from q/r<=1/sqrt(d) and q*n/(r^2 s)<=q^2 d/r^2<=1. For the lower bound on alpha ell, if ell=r then alpha ell=r^2 s/n>=q>=1; otherwise alpha ell>=C. In particular the work per trial is
```
O(r Lq + (q + t^2/r) log(2+r))
 = O(t sqrt(Lq Lt)).
```
For the last equality log(2+r)=O(Lt), the q term is controlled by Lt/Lq=O(d), and, if r is not capped at n, r>=K t sqrt(lambda). If r is capped at n, t^2/r <= t^2/(t sqrt(lambda)) up to an absolute constant as lambda=O(d) and n/t=s sqrt(d)>=2 sqrt(d). The same bound in all rounding cases follows. No knowledge of the actual position or rank ordering of repeated keys is used.

### 2.1 Constant probability of a witness

Analyze the strict total order of all n positions obtained by splitting ties in increasing identifier order. True repeated classes are contiguous rank intervals of length s. Let E be all unordered equal-key pairs, P=|E|=d binom(s,2)=Theta(d s^2). Let X count pairs in E with both endpoints sampled and lying in the same chosen window, summed over windows. X>0 gives a witness: if none was obtained during multiselection then actual window sorting sees equality, since equality-free comparisons would follow exactly the strict tie-split executions.

For a pair conditioned sampled, its number of sampled intervening ranks has expectation <=2rs/n (n>=8). If ell<r, our choice C ensures ell>=4+8 alpha, so Markov gives probability at least 1/2 of linear sample-rank distance at most ell/2 (rounding may enlarge the chosen C); a uniform cyclic start then covers both with probability at least ell/(2r). If ell=r every pair is covered. For all pairs the conditional covering probability is at most ell/r. With probabilities of touching two specified positions between constant multiples of (r/n)^2, this proves
```
E X = Theta( w P (r/n)^2 ell/r )
    = Theta( alpha ell ) = Theta(1).
```

For the second moment, expand over two windows and two pairs, keeping multiplicities. Set p=ell/r. Distinct specified j positions are all sampled with probability (r)_j/(n)_j <= (r/n)^j. Conditional on the sample, distinct windows are independent and each pair is covered with probability <=p.

* Identical summands cost EX. Same pair, different windows cost at most w^2 P (r/n)^2 p^2 = O(EX), since wp=O(1).
* Distinct pairs sharing an endpoint number at most 2Ps as ordered pairs. For one or two distinct windows their cost is bounded by O(w P s (r/n)^3 p (1+wp))=O(EX), since alpha=O(1).
* Disjoint pairs in distinct windows cost at most w^2 P^2 (r/n)^4 p^2=O((EX)^2).

For disjoint pairs in the same window a literal gap census supplies the remaining bound. Fix the first pair and its lower true-rank endpoint x on the circular n-rank axis. For each second pair use its lower true-rank endpoint z. If both pairs lie in one cyclic sample window, at least one of the oriented circular open arcs from x to z and from z to x has at most ell sampled positions. Conditional that all four endpoints are sampled, the number of additional sampled positions on such an arc is Hypergeo(n-4,g,r-4), where g is the number of arc positions excluding the other two endpoints. For each oriented g, the actual arc length differs by at most two deleted endpoints, so at most three starts z are possible, and each z is the lower endpoint of at most s-1 equal pairs. Thus the sum, over second disjoint pairs, of the necessary-gap probability is at most
```
6 s sum_{g=0}^{n-4} Pr[ Hypergeo(n-4,g,r-4) <= ell ]
 = O(s n ell/r).
```
For the last identity, sample R=r-4 marked positions uniformly from N=n-4 ordered locations. The sum over prefix lengths g=0,...,N is the expected (ell+1)-st marked position if ell<R, namely (ell+1)(N+1)/(R+1), or N+1 otherwise. The expectation follows from the uniform composition of N-R empty positions into R+1 spacings. In either case it is O(n ell/r), since r>=8, ell>=2. Given the necessary gap and the sample, the probability of a suitable window start is at most p. The same-window disjoint-pair contribution is therefore at most
```
O(w P s (n ell/r) (r/n)^4 p)
 = O(EX * s r ell/n) = O(EX).
```
Consequently E X^2=O(EX+(EX)^2), and Cauchy-Schwarz gives Pr[X>0]>=c for an absolute c>0. This proof includes all adversarial arrangements of the repeated classes among the singleton keys. It neither assumes random value order nor treats correlated pair indicators as independent.

Repeat independent trials, interleaving their comparison steps with a deterministic full-list sort and duplicate test. If the input has another profile or is distinct, the fallback terminates correctly, so the algorithm has no promised-input correctness requirement. On the specified profile its expected comparison count before obtaining a witness is at most a constant times one trial cost by the geometric success bound. This establishes the upper bound.

## 3. Two comparison entropy lemmas

All runs in this section are on a uniformly random strict total order on named positions. An algorithm with at most T comparisons has at most 2^T strict-outcome transcripts (pad shorter paths; redundant self-comparisons with fixed outcome can be omitted). For each transcript its compared pair set is fixed, has size <=T, and comprises at most 2^T subsets. Randomized algorithms follow by conditioning on independent coins.

**Lemma A (internal-vertex budget).** Partition the n ordered ranks into q0=floor(n/b) blocks of size b, plus a final remainder of size <b. Call a vertex internal if some comparison joins it to another vertex in its own block. The number V of distinct such vertices satisfies
```
E V <= C0 T / log(2+q0)
```
for an absolute C0.

For q0 bounded this is immediate from V<=2T. Otherwise if V>=2a, the graph of internal comparison edges contains a forest of at least a edges, because each nontrivial connected component has at least two vertices. Take any a such forest edges, with at most 2a vertices. For a fixed forest and a<=n/4, reveal the rank of each component root and then the other vertex ranks in parent-before-child order. Each nonroot must occupy the parent's fixed block, giving conditional probability at most b/(n-2a)>=0 and at most 2/q0. No independence of edges is assumed. The forest event is thus at most (2/q0)^a. Union bounding over transcripts and edge subsets yields
```
Pr[V>=2a] <= min(1, 2^(2T) (2/q0)^a), a<=floor(n/4).
```
Here and below the trivial bound V<=min(n,2T) is used. To sum the tail let L=log2(q0/2). If T>=n L/64 the desired bound follows from V<=n. Otherwise sum the geometric tail after a>=ceil(4T/L) (within the valid range for n sufficiently large; bounded n is absorbed into the universal constant). The remaining tail above n/2 is at most n times its probability at a=floor(n/4), which is exponentially small. When T>=L/8, the integer rounding and leading constant are O(T/L). When 1<=T<L/8, V<=2T<n/2 and the sum from a=1 is O(2^(-3L/4))=O(T/L). T=0 is immediate. This proves the claimed absolute bound, including sublogarithmic T.

**Lemma B (adjacent-rank comparison budget).** On v named positions with a uniform strict order, at most u comparisons yield K unordered directly compared pairs that are consecutive in the full v-position rank order. Then
```
E K <= C1 (1 + u/log(2+v)).
```
The consecutive-rank edges form a path, so K>=2a gives a disjoint matching of size a. For any fixed matching of a label pairs, at most 2^a (v-a)! of the v! permutations put all its pairs adjacent (contract each pair into one oriented unit). For a<=v/2 this probability is at most (4/v)^a. Union bound over at most 2^u transcripts and 2^u subsets, followed by the same geometric summation (using K<=v, with bounded v trivial), gives the result. In particular this lemma is a derived general counting statement, not an assumption that sorting is optimal on a random subset.

## 4. Lower bound: hidden rank block and local sampling

Put b=ds and q0=floor(n/b), so q0>=1 and q0=Theta(q). Construct this distribution over the specified profile: first sample a uniform strict ordering of all n named positions, and then choose independently a uniformly random block H from the q0 full rank blocks in Lemma A. Collapse consecutive groups of s ranks in H to a common key, retaining all other ranks as distinct keys. The total ordered values and position permutation are valid adversarial inputs.

Any correct algorithm reporting a pair or existence must observe an equality comparison: before one, the transcript is consistent with all-distinct keys. Freeze its random coins and run it on the underlying strict order for a comparison budget T. Until the first equality on the collapsed input, its transcript is identical. In particular successful runs must directly compare an equal pair inside H in the strict transcript. We may pad the strict run with no-op steps when it stops early. Let V_H be distinct vertices ever compared to another member of H, and u_H the number of comparisons internal to H, during this strict run. Averaging over the independent H and applying Lemma A gives
```
E V_H <= C0 T/(q0 L),    E u_H <= T/q0,
L = log(2+q0).
```
These are bounds for actual queried comparison endpoints; no access cost to other positions is charged in the lower bound.

Suppose worst-case expected cost on the profile is T0. Truncation after T=max(1,ceil(8T0)) comparisons finds an equality with probability at least 7/8 on this distribution. Conversely it suffices to lower bound T for any truncated algorithm of constant success probability. The cap models include algorithms that are nonuniform in the profile.

### 4.1 Local cap facts

Fix H, the membership of all labels in H, the complete strict rank ordering of exterior labels, and the random coins. Cross-block comparisons have predetermined outcomes and reveal no information about ranks inside H. Whenever a new label participates in an internal comparison, its unknown rank in H is uniform among the unused ranks, conditional on the entire strict rank assignment of previous internal labels: this follows from uniform permutation and the fact that choosing the next fresh label depends only on information already obtained. Thus for an execution interrupted after v distinct internal labels and u internal comparisons, the internal computation is represented by v ranks sampled uniformly without replacement, in a random order, with fresh labels mapped to sample indices in order of first internal participation. Pad unused sample labels arbitrarily. Strict comparisons depend solely on their relative order permutation, independently of the sorted sample ranks. The comparison tree on these v sample labels has at most u internal comparisons. The interruption is coherent: before either cap is exceeded all observed comparisons are genuine.

A necessary condition to find equality is that the sample contains a repeated pair. By union bound its probability is at most
```
binom(v,2) d binom(s,2)/binom(b,2) <= O(v^2/d).
```
For v=1 this probability is zero. In particular, if constant success is possible then E V_H=Omega(sqrt(d)): interrupt at v0=max(1,floor(c sqrt(d))) for a sufficiently small absolute c. The capped computation succeeds with probability at most a small constant, whereas the probability of reaching a larger internal count is at most E V_H/(v0+1), by Markov. This remains true for bounded d since v0=1 suffices there. Combining with the internal-vertex budget gives
```
T >= c2 q0 sqrt(d) L.
```

For the sharper other regime, sample v slots uniformly among the b=ds ranks. The chance of **any three** sampled ranks in one collapsed class is at most
```
binom(v,3) d binom(s,3)/binom(b,3) <= O(v^3/d^2),
```
where the count is zero for v<3 or s=2. On the complementary event, a compared equal pair must be consecutive in the sample order. The v+1 empty spacings of a uniform sorted sample form a uniform nonnegative composition of b-v into v+1 slots. Thus for any of the internal consecutive gaps the probability its number of empty ranks equals g is at most v/b (maximum at g=0); explicitly the numerator is binom(b-g-1,v-1) over binom(b,v), with zero outside its feasible range. Two consecutive sampled ranks that belong to one collapsed class require g<=s-2, so the probability is at most (s-1)v/b<=v/d. This upper bound holds for every fixed consecutive sample-rank position, without assumptions on what the algorithm chooses to compare.

Independence of the strict relative permutation from the sample rank subset, and Lemma B, now imply the capped success bound
```
Pr[detect equality] <= O( (v/d)(1+u/log(2+v)) + v^3/d^2 ).
```
The argument does not condition the sample rank distribution on a transcript with ties. It analyzes the single strict run, with the event of ever hitting an equal pair afterward. It is valid uniformly in the exterior conditioning and the coins, hence also unconditionally.

### 4.2 Combining budgets

If L>=log(2+d)/10, the birthday/internal-vertex lower T>=c2 q0 sqrt(d) L already implies the desired order, because log(2+t)=Theta(L+log(2+d)). Otherwise d is the dominant logarithm. Suppose T is below a sufficiently small absolute multiple of q0 sqrt(d L log(2+d)); larger T is already adequate. Set
```
v = min(b, ceil(K0 T/(q0 L))),
u = ceil(K0 T/q0),
```
where K0 is a sufficiently large absolute constant, at least 64(1+C0). By Markov the probability of exceeding either resource cap in the strict run is <=1/32 in total (the v=b cap cannot be exceeded). Therefore the capped computation still detects equality with probability at least 3/4. The first lower T>=c2 q0 sqrt(d) L gives v>=c3 sqrt(d) and u>=c3 sqrt(d). For all sufficiently large d, under the supposition on T we have v=O(sqrt(d log(2+d)))<b and log(2+v)=Omega(log(2+d)). The triple term v^3/d^2=O(log(2+d)^(3/2)/sqrt(d)) tends to zero; also v/d tends to zero. Consequently the capped bound forces
```
v u >= c4 d log(2+d).
```
Since v=O(T/(q0 L)), u=O(T/q0) (rounding absorbed by the earlier lower), this gives T^2>=c5 q0^2 d L log(2+d). The remaining bounded values of d are covered by the first lower with an absolute constant. In conjunction with T>=c2 q0 sqrt(d)L, we obtain
```
T = Omega( q0 sqrt(d) sqrt(L (L+log(2+d))) )
  = Omega( t sqrt(log(2+q) log(2+t)) ).
```
The hard profile distribution is independent of the coins and incorporates no assumption about the algorithm's behavior outside the profile except ordinary correct duplicate detection. The Markov truncation therefore turns this into the claimed worst-case expected comparison lower, and completes the theorem.

## 5. Reproduction

The accompanying standard-library Python fixture is a small exact combinatorial audit, not a proof replacement and not a performance benchmark. It checks matching counts, forest placement probabilities, uniform sample spacings, literal numerator counts for one/two rank windows, conditional gap census, and actual comparison window extraction on finite repeated-key lists. All arithmetic relevant to equality/probability is integer or Fraction; no input is external. Run `bash reproduce.sh` to print the deterministic evidence. Forward-looking claims about unrestricted multiplicity profiles, finite alphabets or hardware throughput are deliberately excluded.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 150,170 exact controls/counters; these finite checks supplement the proof. The profile is homogeneous in repetition multiplicity; the algorithm is profile-tailored but universally correct. No arbitrary-profile sharp theorem or uniform adaptation guarantee is asserted.
