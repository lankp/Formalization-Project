/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertPointAddition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs;
the graph of a point is in a module of its own.
-/
module

public import SchemeTheory.Divisors.EffectiveCartier.Difference
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDivisor
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.PointGraph
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.Degree
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Adding a point to a Hilbert family

Let $X \to S$ be smooth of relative dimension one, and suppose that the Hilbert functors
$\mathrm{Hilb}^d_{X/S}$ and $\mathrm{Hilb}^{d+1}_{X/S}$ are represented by $H$ and $H'$. The
morphism $H \times_S X \to H'$, $(D, x) \mapsto D + \Gamma_x$, is finite locally free of degree $d +
1$. The ideal sheaf of $D + \Gamma_x$ is the product of those of $D$ and of the graph $\Gamma_x$.

## Main definitions

* `DCAG.Hilbert.familyAddPoint`: the Hilbert family $D + \Gamma_x$.
* `DCAG.Hilbert.IsPointAddition`: the property of a morphism $H \times_S X \to H'$ that it is
  $(D, x) \mapsto D + \Gamma_x$.
* `DCAG.Hilbert.addPoint`: this morphism, for separated $X \to S$.

## Main results

* `DCAG.Hilbert.IsPointAddition.isFiniteLocallyFreeOfRank_left`: it is finite locally free of degree
  $d + 1$.
* `DCAG.Hilbert.isPointAddition_addPoint`: it exists for separated $X \to S$.
* `DCAG.Divisors.eq_of_mul_eq_mul_of_isEffectiveCartierDivisor`: an effective Cartier divisor can be
  cancelled from a sum.

## Implementation notes

The morphism is defined only if the graph of the projection $H \times_S X \to X$ is closed. For $d =
0$ this is the diagonal of $X$ over $S$. Therefore `DCAG.Hilbert.addPoint` assumes that $X$ is
separated over $S$, whereas the degree is computed for every morphism with the property
`DCAG.Hilbert.IsPointAddition`.

## References

* [Stacks Project, Tag 0B9E](https://stacks.math.columbia.edu/tag/0B9E)
* [Stacks Project, Tag 0B9F](https://stacks.math.columbia.edu/tag/0B9F)
* [Stacks Project, Tag 0B9G](https://stacks.math.columbia.edu/tag/0B9G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Divisors

/-- If `r` is left regular and `(r) I = (r) J`, then `I = J`. -/
private theorem eq_of_span_singleton_mul_eq_span_singleton_mul {R : Type*} [CommSemiring R]
    {r : R} (hr : IsLeftRegular r) {I J : Ideal R}
    (h : Ideal.span {r} * I = Ideal.span {r} * J) : I = J := by
  have key {I J : Ideal R} (h : Ideal.span {r} * I ≤ Ideal.span {r} * J) : I ≤ J := fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := Ideal.span_singleton_mul_le_span_singleton_mul.mp h a ha
    exact hr hab ▸ hb
  exact le_antisymm (key h.le) (key h.ge)

/-- **An effective Cartier divisor can be cancelled**: if `K` is the ideal sheaf of an effective
Cartier divisor and `K I = K J`, then `I = J`. -/
theorem eq_of_mul_eq_mul_of_isEffectiveCartierDivisor {Y : Scheme.{u}} {K I J : Y.IdealSheafData}
    (hK : IsEffectiveCartierDivisor K) (h : K * I = K * J) : I = J := by
  choose U hU hyU r hr hKr using
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor K hK
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun y : Y ↦ ⟨U y, hU y⟩)
    (eq_top_iff.2 fun z _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨z, hyU z⟩) fun y ↦ ?_
  refine eq_of_span_singleton_mul_eq_span_singleton_mul (hr y).left ?_
  have hy := congrArg (fun L : Y.IdealSheafData ↦ L.ideal ⟨U y, hU y⟩) h
  simpa only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hKr y] using hy

end DCAG.Divisors

namespace DCAG.Hilbert

variable {S : Scheme.{u}}

/-! ### The sum of a Hilbert family and a graph -/

/-- **The sum `D + Γ_x` of a Hilbert family `D` of degree `d` and the graph of `x : T ⟶ X`**, a
Hilbert family of degree `d + 1`. -/
def familyAddPoint (X T : Over S) [SmoothOfRelativeDimension 1 X.hom] {d : ℕ}
    (D : HilbertFamily X T d) (x : T ⟶ X)
    (hx : IsClosedImmersion (pointGraph X T x)) : HilbertFamily X T (d + 1) where
  ideal := D.ideal * pointIdeal X T x
  isFiniteLocallyFreeOfRank :=
    have := hx
    have := D.isFiniteLocallyFreeOfRank
    have := isFiniteLocallyFreeOfRank_pointIdeal X T x
    isFiniteLocallyFreeOfRank_mul ((Over.pullback T.hom).obj X).hom D.ideal
      (pointIdeal X T x) d 1

/-- The ideal sheaf of `D + Γ_x` is the product of those of `D` and `Γ_x`. -/
@[simp]
theorem familyAddPoint_ideal (X T : Over S) [SmoothOfRelativeDimension 1 X.hom] {d : ℕ}
    (D : HilbertFamily X T d) (x : T ⟶ X) (hx : IsClosedImmersion (pointGraph X T x)) :
    (familyAddPoint X T D x hx).ideal = D.ideal * pointIdeal X T x :=
  rfl

/-- **A Hilbert family of degree `d + 1` that contains the graph of `x` is the sum of a Hilbert
family of degree `d` and the graph.** -/
theorem exists_familyAddPoint_eq {X T : Over S} [SmoothOfRelativeDimension 1 X.hom] {d : ℕ}
    (D : HilbertFamily X T (d + 1)) (x : T ⟶ X) (h : D.ideal ≤ pointIdeal X T x) :
    ∃ D' : HilbertFamily X T d, D.ideal = D'.ideal * pointIdeal X T x := by
  have hx := isClosedImmersion_pointGraph_of_le D x h
  have := isFiniteLocallyFreeOfRank_pointIdeal X T x
  have := D.isFiniteLocallyFreeOfRank
  obtain ⟨E, hE, hrank⟩ := exists_isFiniteLocallyFreeOfRank_sub_mul_eq_of_le
    ((Over.pullback T.hom).obj X).hom (pointIdeal X T x) D.ideal 1 (d + 1) h
  rw [Nat.add_sub_cancel] at hrank
  exact ⟨⟨E, hrank⟩, hE.trans (mul_comm _ _)⟩

/-! ### The morphism of the sum -/

/-- **Point addition**: the property of a morphism `f : H ×_S X ⟶ H'`, where `H` and `H'` represent
`Hilb^d_{X/S}` and `Hilb^{d+1}_{X/S}`, that `f(D, x) = D + Γ_x` for every Hilbert family `D` and
every `x : T ⟶ X`. -/
def IsPointAddition {X H H' : Over S} {d : ℕ} (hH : RepresentsHilbertFunctorOfRank X H d)
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) (f : H ⨯ X ⟶ H') : Prop :=
  ∀ (T : Over S) (g : T ⟶ H ⨯ X),
    (hH'.family (g ≫ f)).ideal =
      (hH.family (g ≫ prod.fst)).ideal * pointIdeal X T (g ≫ prod.snd)

namespace IsPointAddition

variable {X H H' : Over S} {d : ℕ}
  {hH : RepresentsHilbertFunctorOfRank X H d}
  {hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)} {f : H ⨯ X ⟶ H'}

/-- The Hilbert family of `g ≫ f` contains the graph of the second component of `g`. -/
theorem family_ideal_le (hf : IsPointAddition hH hH' f) (T : Over S) (g : T ⟶ H ⨯ X) :
    (hH'.family (g ≫ f)).ideal ≤ pointIdeal X T (g ≫ prod.snd) := by
  rw [hf T g]
  exact fun _ ↦ Ideal.mul_le_right

/-- The graph of the second component of a morphism `T ⟶ H ×_S X` is closed. -/
theorem isClosedImmersion_pointGraph (hf : IsPointAddition hH hH' f) (T : Over S)
    (g : T ⟶ H ⨯ X) : IsClosedImmersion (pointGraph X T (g ≫ prod.snd)) :=
  isClosedImmersion_pointGraph_of_le (hH'.family (g ≫ f)) _ (hf.family_ideal_le T g)

/-- Two morphisms `T ⟶ H ×_S X` are equal if their composites with `f` and with the projection to
`X` are. -/
theorem eq_of_comp_eq [SmoothOfRelativeDimension 1 X.hom]
    (hf : IsPointAddition hH hH' f) {T : Over S} (g g' : T ⟶ H ⨯ X)
    (ha : g ≫ f = g' ≫ f) (hx : g ≫ prod.snd = g' ≫ prod.snd) : g = g' := by
  have hci := hf.isClosedImmersion_pointGraph T g
  have := isFiniteLocallyFreeOfRank_pointIdeal X T (g ≫ prod.snd)
  have hfl : DCAG.Morphisms.IsFiniteLocallyFree
      ((pointIdeal X T (g ≫ prod.snd)).subschemeι ≫ ((Over.pullback T.hom).obj X).hom) :=
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have hK := (isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree
    ((Over.pullback T.hom).obj X).hom (pointIdeal X T (g ≫ prod.snd))).1
  refine prod.hom_ext ?_ hx
  refine hH.family.injective (HilbertFamily.ext ?_)
  refine DCAG.Divisors.eq_of_mul_eq_mul_of_isEffectiveCartierDivisor hK ?_
  have he := congrArg (fun t ↦ (hH'.family t).ideal) ha
  rw [hf T g, hf T g', ← hx] at he
  simpa only [mul_comm] using he

end IsPointAddition

/-- The universal Hilbert family of degree `d + 1`. -/
private def universalFamily {X H' : Over S} {d : ℕ}
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) : HilbertFamily X H' (d + 1) :=
  hH'.family (𝟙 H')

namespace IsPointAddition

variable {X H H' : Over S} {d : ℕ}
  {hH : RepresentsHilbertFunctorOfRank X H d}
  {hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)} {f : H ⨯ X ⟶ H'}

/-- The ideal sheaf of the Hilbert family of `t : T ⟶ H'` is the inverse image of that of the
universal one. -/
private theorem family_ideal_eq_comap {T : Over S}
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) (t : T ⟶ H') :
    (hH'.family t).ideal =
      (universalFamily hH').ideal.comap (familyBaseChangeMap X t) := by
  rw [universalFamily, ← hH'.naturality t (𝟙 H'), Category.comp_id]

/-- If the Hilbert family of `t : T ⟶ H'` contains the graph of `x`, then `(x, t) : T ⟶ X ×_S H'`
factors through the universal one. -/
private theorem universal_ideal_le_ker {T : Over S}
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) (t : T ⟶ H') (x : T ⟶ X)
    (h : (hH'.family t).ideal ≤ pointIdeal X T x) :
    (universalFamily hH').ideal ≤
      (pointGraph X T x ≫ familyBaseChangeMap X t).ker := by
  rw [← Scheme.IdealSheafData.map_ker]
  refine Scheme.IdealSheafData.le_map_iff_comap_le.mpr ?_
  rw [← family_ideal_eq_comap hH' t]
  exact h

/-- **The morphism from `H ×_S X` to the universal Hilbert family of degree `d + 1`** with
components `f` and the projection to `X`. -/
private def incidence (hf : IsPointAddition hH hH' f) :
    (H ⨯ X).left ⟶ (universalFamily hH').ideal.subscheme :=
  IsClosedImmersion.lift (universalFamily hH').ideal.subschemeι
    (pointGraph X (H ⨯ X) prod.snd ≫ familyBaseChangeMap X f)
    (by
      rw [(universalFamily hH').ideal.ker_subschemeι]
      refine universal_ideal_le_ker hH' f prod.snd ?_
      simpa only [Category.id_comp] using hf.family_ideal_le (H ⨯ X) (𝟙 _))

/-- The composite of `incidence` and the inclusion into `X ×_S H'`. -/
private theorem incidence_comp_subschemeι (hf : IsPointAddition hH hH' f) :
    hf.incidence ≫ (universalFamily hH').ideal.subschemeι =
      pointGraph X (H ⨯ X) prod.snd ≫ familyBaseChangeMap X f :=
  IsClosedImmersion.lift_fac _ _ _

/-- The composite of `incidence` and the morphism to `H'` is `f`. -/
private theorem incidence_comp_hom (hf : IsPointAddition hH hH' f) :
    hf.incidence ≫ (universalFamily hH').ideal.subschemeι ≫
        ((Over.pullback H'.hom).obj X).hom = f.left := by
  rw [← Category.assoc, hf.incidence_comp_subschemeι, Category.assoc,
    familyBaseChangeMap_comp_hom, ← Category.assoc, pointGraph_comp_hom, Category.id_comp]

/-- The composite of `incidence` and the morphism to `X` is the projection. -/
private theorem incidence_comp_fst (hf : IsPointAddition hH hH' f) :
    hf.incidence ≫ (universalFamily hH').ideal.subschemeι ≫
        pullback.fst X.hom H'.hom = (prod.snd : H ⨯ X ⟶ X).left := by
  rw [← Category.assoc, hf.incidence_comp_subschemeι, Category.assoc,
    familyBaseChangeMap_fst, pointGraph_comp_fst]

/-- If the Hilbert family of `t : T ⟶ H'` contains the graph of `x`, then `t = g ≫ f` for a morphism
`g : T ⟶ H ×_S X` with second component `x`. -/
private theorem exists_comp_eq [SmoothOfRelativeDimension 1 X.hom]
    (hf : IsPointAddition hH hH' f) {T : Over S} (t : T ⟶ H')
    (x : T ⟶ X) (h : (hH'.family t).ideal ≤ pointIdeal X T x) :
    ∃ g : T ⟶ H ⨯ X, g ≫ f = t ∧ g ≫ prod.snd = x := by
  obtain ⟨D', hD'⟩ := exists_familyAddPoint_eq (hH'.family t) x h
  refine ⟨prod.lift (hH.family.symm D') x, ?_, prod.lift_snd _ _⟩
  refine hH'.family.injective (HilbertFamily.ext ?_)
  rw [hf T (prod.lift (hH.family.symm D') x), prod.lift_fst, prod.lift_snd,
    Equiv.apply_symm_apply]
  exact hD'.symm

/-- A morphism `v` over `S` to the universal Hilbert family with components `x` and `t` factors
through `incidence`. -/
private theorem exists_comp_incidence_eq_of [SmoothOfRelativeDimension 1 X.hom]
    (hf : IsPointAddition hH hH' f) {T : Over S}
    (t : T ⟶ H') (x : T ⟶ X) (v : T.left ⟶ (universalFamily hH').ideal.subscheme)
    (hv : v ≫ (universalFamily hH').ideal.subschemeι =
      pointGraph X T x ≫ familyBaseChangeMap X t) :
    ∃ g : T ⟶ H ⨯ X, g.left ≫ hf.incidence = v := by
  have hle : (hH'.family t).ideal ≤ pointIdeal X T x := by
    rw [family_ideal_eq_comap hH' t, pointIdeal]
    refine Scheme.IdealSheafData.le_map_iff_comap_le.mp ?_
    rw [Scheme.IdealSheafData.map_ker, ← hv]
    simpa only [Scheme.IdealSheafData.ker_subschemeι] using
      Scheme.Hom.le_ker_comp v (universalFamily hH').ideal.subschemeι
  obtain ⟨g, hgt, hgx⟩ := hf.exists_comp_eq t x hle
  refine ⟨g, (cancel_mono (universalFamily hH').ideal.subschemeι).mp ?_⟩
  rw [Category.assoc, hf.incidence_comp_subschemeι, hv]
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, familyBaseChangeMap_fst, pointGraph_comp_fst]
    rw [← Over.comp_left, hgx]
  · simp only [Category.assoc, familyBaseChangeMap_snd, pointGraph_comp_snd_assoc]
    rw [← Over.comp_left, hgt]

/-- Every morphism to the universal Hilbert family factors through `incidence`. -/
private theorem exists_comp_incidence_eq [SmoothOfRelativeDimension 1 X.hom]
    (hf : IsPointAddition hH hH' f)
    (T : Scheme.{u}) (v : T ⟶ (universalFamily hH').ideal.subscheme) :
    ∃ g : T ⟶ (H ⨯ X).left, g ≫ hf.incidence = v := by
  obtain ⟨g, hg⟩ := hf.exists_comp_incidence_eq_of
    (T := Over.mk (v ≫ (universalFamily hH').ideal.subschemeι ≫
      pullback.snd X.hom H'.hom ≫ H'.hom))
    (Over.homMk (v ≫ (universalFamily hH').ideal.subschemeι ≫ pullback.snd X.hom H'.hom)
      (by simp only [Over.mk_hom, Category.assoc]))
    (Over.homMk (v ≫ (universalFamily hH').ideal.subschemeι ≫ pullback.fst X.hom H'.hom)
      (by simp only [Over.mk_hom, Category.assoc, pullback.condition]))
    v (by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, familyBaseChangeMap_fst, pointGraph_comp_fst,
          Over.homMk_left]
      · simp only [Category.assoc, familyBaseChangeMap_snd, pointGraph_comp_snd_assoc,
          Over.homMk_left])
  exact ⟨g.left, hg⟩

/-- `incidence` is a monomorphism. -/
private theorem mono_incidence [SmoothOfRelativeDimension 1 X.hom]
    (hf : IsPointAddition hH hH' f) : Mono hf.incidence := by
  constructor
  intro T u u' h
  have ha : u ≫ f.left = u' ≫ f.left := by
    have := congrArg (fun m ↦ m ≫ (universalFamily hH').ideal.subschemeι ≫
      ((Over.pullback H'.hom).obj X).hom) h
    simpa only [Category.assoc, hf.incidence_comp_hom] using this
  have hxl : u ≫ (prod.snd : H ⨯ X ⟶ X).left = u' ≫ (prod.snd : H ⨯ X ⟶ X).left := by
    have := congrArg (fun m ↦ m ≫ (universalFamily hH').ideal.subschemeι ≫
      pullback.fst X.hom H'.hom) h
    simpa only [Category.assoc, hf.incidence_comp_fst] using this
  have hb : u' ≫ (H ⨯ X).hom = u ≫ (H ⨯ X).hom := by
    have hw : f.left ≫ H'.hom = (H ⨯ X).hom := Over.w f
    rw [← hw, ← Category.assoc, ← Category.assoc, ha]
  exact congrArg Over.Hom.left
    (hf.eq_of_comp_eq (T := Over.mk (u ≫ (H ⨯ X).hom))
      (Over.homMk u (by simp only [Over.mk_hom]))
      (Over.homMk u' (by simp only [Over.mk_hom]; exact hb))
      (Over.OverMorphism.ext (by simpa only [Over.comp_left, Over.homMk_left] using ha))
      (Over.OverMorphism.ext (by simpa only [Over.comp_left, Over.homMk_left] using hxl)))

/-- `incidence` is an isomorphism. -/
private theorem isIso_incidence [SmoothOfRelativeDimension 1 X.hom]
    (hf : IsPointAddition hH hH' f) : IsIso hf.incidence := by
  have := hf.mono_incidence
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ⟨fun u u' h ↦ ?_, ?_⟩
  · exact (cancel_mono hf.incidence).mp h
  · exact hf.exists_comp_incidence_eq T

/-- **Point addition is finite locally free of degree `d + 1`** [Stacks, Tag 0B9G]. -/
@[stacks 0B9G]
theorem isFiniteLocallyFreeOfRank_left [SmoothOfRelativeDimension 1 X.hom]
    (hf : IsPointAddition hH hH' f) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank f.left (d + 1) := by
  have hπ : DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      ((universalFamily hH').ideal.subschemeι ≫ ((Over.pullback H'.hom).obj X).hom) (d + 1) :=
    (universalFamily hH').isFiniteLocallyFreeOfRank
  have := hf.isIso_incidence
  have := DCAG.Morphisms.isFiniteLocallyFreeOfRank_precomp (asIso hf.incidence)
    ((universalFamily hH').ideal.subschemeι ≫ ((Over.pullback H'.hom).obj X).hom) hπ
  rwa [asIso_hom, hf.incidence_comp_hom] at this

end IsPointAddition

/-! ### Existence for separated curves -/

variable {X H H' : Over S} [SmoothOfRelativeDimension 1 X.hom] {d : ℕ}

/-- **The morphism `Hilb^d_{X/S} ×_S X ⟶ Hilb^{d+1}_{X/S}`, `(D, x) ↦ D + Γ_x`**, for a separated
smooth relative curve `X` over `S`. -/
def addPoint [IsSeparated X.hom] (hH : RepresentsHilbertFunctorOfRank X H d)
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) : H ⨯ X ⟶ H' :=
  hH'.family.symm (familyAddPoint X (H ⨯ X) (hH.family prod.fst) prod.snd
    (isClosedImmersion_pointGraph_of_isSeparated X (H ⨯ X) prod.snd))

/-- **The morphism `addPoint` is point addition.** -/
theorem isPointAddition_addPoint [IsSeparated X.hom]
    (hH : RepresentsHilbertFunctorOfRank X H d)
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) :
    IsPointAddition hH hH' (addPoint hH hH') := by
  intro T g
  have hci := isClosedImmersion_pointGraph_of_isSeparated X (H ⨯ X) (prod.snd : H ⨯ X ⟶ X)
  rw [hH'.naturality g (addPoint hH hH'), addPoint, Equiv.apply_symm_apply,
    familyAddPoint_ideal, DCAG.IdealSheaf.comap_mul,
    pointIdeal_comap_familyBaseChangeMap X g prod.snd, hH.naturality g prod.fst]

end DCAG.Hilbert

end
