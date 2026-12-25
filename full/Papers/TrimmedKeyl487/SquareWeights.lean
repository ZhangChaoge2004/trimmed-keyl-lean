import Papers.TrimmedKeyl487.SquareMaximum

open QIT QIT.TensorPower Matrix
open scoped Kronecker ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def weightPrefix (k : ℕ) (lam : Fin d → ℕ) := ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), lam i

theorem shiftedPrefix {lam : Fin d → ℕ} {x : Word d n → ℂ} (hw : WeightVector lam x)
    {i j : Fin d} (hij : i < j) {w : Word d n} (hn : (genUnit n i j *ᵥ x) w ≠ 0) (k : ℕ) :
    weightPrefix k lam ≤ weightPrefix k (weight n w) := by
  let S := Finset.univ.filter (fun p : Fin d => p.val < k)
  have h := Finset.sum_congr (s₁ := S) rfl (fun p _ => shiftedCoordinate hw i j hn p)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',S,Finset.mem_filter,Finset.mem_univ,
    true_and] at h
  unfold weightPrefix
  split_ifs at h <;> omega

theorem orbitPrefix {lam : Fin d → ℕ} {x : Word d n → ℂ} (hx : Highest lam x)
    {z : Word d n → ℂ} (hz : z ∈ orbit x) {w : Word d n} (hw : z w ≠ 0) (k : ℕ) :
    weightPrefix k (weight n w) ≤ weightPrefix k lam := by
  classical
  let S := Finset.univ.filter (fun u : Word d n =>
    weightPrefix k (weight n w) ≤ weightPrefix k (weight n u) ∧ ∃ y ∈ orbit x, y u ≠ 0)
  have hs : S.Nonempty :=
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,z,hz,hw⟩⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S (fun u => weightCost (weight n u)) hs
  obtain ⟨hpre,y,hy,hvy⟩ := (Finset.mem_filter.mp hv).2
  have hi : GenInvariant (orbit x) := fun i j => tensorGenInvariant (orbitPreserves x) (single i j 1)
  obtain ⟨q,hq,hvq,hwt⟩ := extractWeight hi hy hvy
  have htop : Highest (weight n v) q := by
    refine ⟨hwt,?_⟩
    intro i j hij
    by_contra hn
    obtain ⟨u,hu⟩ := Function.ne_iff.mp hn
    have hpre' := hpre.trans (shiftedPrefix hwt hij (w := u) hu k)
    have hle := hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpre',_,hi i j _ hq,hu⟩)
    have hcost := shiftedCost hwt i j (w := u) hu
    change weightCost (weight n v) ≤ weightCost (weight n u) at hle
    omega
  rw [(highestUnique hx htop (fun he => hvq (congrFun he v)) hq).1]
  exact hpre

variable (a : Diagram d n)

theorem directImage : LinearMap.range (directEmbedding a).mulVecLin = orbit (initialFlag a) :=
  orbitImage a (initialHighest a) (directEmbedding a) (modelColumnOrbit _ _) (modelIso _ _)
    (modelIntertwine _ _)

def RepWeight (mu : Fin d → ℕ) : Prop :=
  ∃ v ∈ LinearMap.range (directEmbedding a).mulVecLin, v ≠ 0 ∧ WeightVector mu v

theorem entryWeight {i : RepIndex a} {w : Word d n} (hw : directEmbedding a w i ≠ 0) :
    RepWeight a (weight n w) := by
  have hi : GenInvariant (orbit (initialFlag a)) := fun p q =>
    tensorGenInvariant (orbitPreserves _) (single p q 1)
  have hc : (directEmbedding a).col i ∈ orbit (initialFlag a) := modelColumnOrbit _ _ _
  obtain ⟨y,hy,hne,hyf⟩ := extractWeight hi hc (w := w) hw
  exact ⟨y,by rwa [directImage],fun hz => hne (congrFun hz w),hyf⟩

theorem repWeightPrefix {mu : Fin d → ℕ} (hm : RepWeight a mu) (k : ℕ) :
    weightPrefix k mu ≤ weightPrefix k (rows a) := by
  obtain ⟨x,hx,hne,hw⟩ := hm
  obtain ⟨w,hw'⟩ := Function.ne_iff.mp hne
  rw [directImage] at hx
  rw [← weightSupport.mp hw w hw']
  exact orbitPrefix (initialHighest a) hx hw' k

theorem squareWeightSplit (t : Diagram d (n+n)) (ht : 0 < subMultiplicity (squareSpace a) t) :
    ∃ mu nu, RepWeight a mu ∧ RepWeight a nu ∧ rows t = mu + nu := by
  let j : Fin (subMultiplicity (squareSpace a) t) := ⟨0,ht⟩
  obtain ⟨w,hw⟩ := Function.ne_iff.mp (subSeedNotZero (squareSpace a) t j)
  obtain ⟨hv,hh⟩ := subSeedMem (squareSpace a) t j
  have hwt := weightSupport.mp hh.1 w hw
  obtain ⟨v,hv⟩ := hv
  rw [mulVecLin_apply] at hv
  have hn : (squareEmbedding a *ᵥ v) w ≠ 0 := by rw [hv];exact hw
  unfold mulVec dotProduct at hn
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hprod : directEmbedding a (wordPair d n n w).1 i.1 *
      directEmbedding a (wordPair d n n w).2 i.2 ≠ 0 := left_ne_zero_of_mul hi
  refine ⟨_,_,entryWeight a (left_ne_zero_of_mul hprod),entryWeight a (right_ne_zero_of_mul hprod),?_⟩
  rw [← hwt]
  funext p
  exact wordPairWeight n n w p

theorem squareDominated (t : Diagram d (n+n)) (ht : 0 < subMultiplicity (squareSpace a) t) (k : ℕ) :
    weightPrefix k (rows t) ≤ 2 * weightPrefix k (rows a) := by
  obtain ⟨mu,nu,hm,hn,he⟩ := squareWeightSplit a t ht
  rw [he,two_mul]
  have hadd : weightPrefix k (mu + nu) = weightPrefix k mu + weightPrefix k nu :=
    Finset.sum_add_distrib
  rw [hadd]
  exact Nat.add_le_add (repWeightPrefix a hm k) (repWeightPrefix a hn k)

end
end TrimmedKeyl487
