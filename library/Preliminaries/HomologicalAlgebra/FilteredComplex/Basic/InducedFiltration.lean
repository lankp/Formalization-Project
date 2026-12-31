/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic/InducedFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ImageToKernel
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.HomologicalAlgebra.Filtration.Basic

/-!
# The filtration induced on the cohomology of a filtered complex

For a complex `K` with a decreasing filtration `F`, the filtration of `H^n(K)` by the images of
`H^n(F^p K)` is computed by subobjects of `K^n`, and weak convergence in one bidegree is expressed
by the subobjects `Z_∞` and `B_∞`.

## Main results

* `CochainComplex.exists_iCycles_pullback_homologyπ_image`: the step `F^p H^n(K)`, read in `K^n`,
  is `Ker(d) ∩ F^p K^n + Im(d)`.
* `CochainComplex.exists_iso_gr_homology_iff`: the quotient `Z_∞/B_∞` is `gr^p H^n(K)`, compatibly
  with the maps from `Ker(d) ∩ F^p K^n`, if and only if `Z_∞ = Ker(d) ∩ F^p K^n + F^{p+1} K^n` and
  `B_∞ = Im(d) ∩ F^p K^n + F^{p+1} K^n`.

## References

* [Stacks Project, Tag 012F](https://stacks.math.columbia.edu/tag/012F)
* [Stacks Project, Tag 012Q](https://stacks.math.columbia.edu/tag/012Q)
* [Stacks Project, Tag 012R](https://stacks.math.columbia.edu/tag/012R)
* [Stacks Project, Tag 012V](https://stacks.math.columbia.edu/tag/012V)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Preadditive Opposite

section Subobjects

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The image of a subobject under `f` lies in the image of `f`. -/
lemma CategoryTheory.Subobject.exists_le_imageSubobject {X Y : C} (f : X ⟶ Y) (U : Subobject X) :
    (Subobject.exists f).obj U ≤ imageSubobject f := by
  rw [Subobject.exists_eq_imageSubobject]
  exact imageSubobject_comp_le _ _

end Subobjects

section StableCyclesAndBoundaries

variable {C : Type u} [Category.{v} C] [Abelian C] {W X Y : C} {d₁ : W ⟶ X} {d₂ : X ⟶ Y}
  {P : ℕ → Subobject W} {Q : ℕ → Subobject Y} {G G' Z B : Subobject X}

/-- The least upper bound of the subobjects `G ∩ d₁(P r) + G'` lies in `Im(d₁) ∩ G + G'`. -/
lemma CategoryTheory.Subobject.isLUB_le_imageSubobject_inf_sup
    (hB : IsLUB (Set.range fun r : ℕ ↦
      G ⊓ (Subobject.«exists» d₁).obj (P r) ⊔ G') B) : B ≤ imageSubobject d₁ ⊓ G ⊔ G' := by
  refine hB.2 ?_
  rintro _ ⟨r, rfl⟩
  exact sup_le_sup_right
    (_root_.le_inf (_root_.inf_le_right.trans (Subobject.exists_le_imageSubobject _ _))
      _root_.inf_le_left) _

/-- A monomorphism to `G` with `x ≫ d₂ = 0` factors through the greatest lower bound of the
subobjects `G ∩ d₂⁻¹(Q r) + G'`. -/
lemma CategoryTheory.Subobject.factors_of_isGLB_of_comp_eq_zero
    (hZ : IsGLB (Set.range fun r : ℕ ↦ G ⊓ (Subobject.pullback d₂).obj (Q r) ⊔ G') Z)
    {T : C} (x : T ⟶ X) [Mono x] (hxG : G.Factors x) (hxd : x ≫ d₂ = 0) : Z.Factors x := by
  refine Subobject.factors_of_le _ (hZ.2 ?_) (Subobject.mk_factors_self x)
  rintro _ ⟨r, rfl⟩
  refine Subobject.mk_le_of_factors _ (Subobject.sup_factors_of_factors_left
    ((Subobject.inf_factors _).2 ⟨hxG, ?_⟩))
  rw [pullback_factors_iff, hxd]
  exact Subobject.factors_zero

end StableCyclesAndBoundaries

section Cycles

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism `y` to `X^n` with `y ≫ d = 0` lifts to the cycles. -/
private lemma exists_comp_iCycles_eq {X : CochainComplex C ℤ} {n : ℤ} {T : C} (y : T ⟶ X.X n)
    (hy : y ≫ X.d n (n + 1) = 0) : ∃ y' : T ⟶ X.cycles n, y' ≫ X.iCycles n = y :=
  ⟨X.liftCycles y (n + 1) (by simp) hy, X.liftCycles_i _ _ _ _⟩

/-- For a subcomplex `L` of `X`, a cycle of `X` that lies in `L^n` is a cycle of `L`. -/
lemma CochainComplex.exists_comp_cyclesMap_eq {X L : CochainComplex C ℤ} (f : L ⟶ X) [Mono f]
    (n : ℤ) {T : C} (y : T ⟶ X.cycles n) (hy : (Subobject.mk (f.f n)).Factors (y ≫ X.iCycles n)) :
    ∃ y' : T ⟶ L.cycles n, y' ≫ HomologicalComplex.cyclesMap f n = y := by
  obtain ⟨(y₀ : T ⟶ L.X n), (hy₀ : y₀ ≫ f.f n = y ≫ X.iCycles n)⟩ :=
    (Subobject.mk_factors_iff (f.f n) _).1 hy
  have hy₀d : y₀ ≫ L.d n (n + 1) = 0 := by
    rw [← cancel_mono (f.f (n + 1)), zero_comp, Category.assoc, ← f.comm n (n + 1),
      ← Category.assoc, hy₀, Category.assoc, X.iCycles_d, comp_zero]
  obtain ⟨y', hy'⟩ := exists_comp_iCycles_eq y₀ hy₀d
  refine ⟨y', ?_⟩
  rw [← cancel_mono (X.iCycles n), Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, hy', hy₀]

/-- For a subcomplex `L` of `X`, the cycles of `X` that lie in `L^n` map onto the image of
`H^n(L)` in `H^n(X)`. -/
lemma CochainComplex.exists_epi_comp_image_ι_homologyMap {X L : CochainComplex C ℤ} (f : L ⟶ X)
    [Mono f] (n : ℤ) (A : Subobject (X.cycles n))
    (hA : A = (Subobject.pullback (X.iCycles n)).obj (Subobject.mk (f.f n))) :
    ∃ β : (A : C) ⟶ image (HomologicalComplex.homologyMap f n), Epi β ∧
      β ≫ image.ι (HomologicalComplex.homologyMap f n) = A.arrow ≫ X.homologyπ n := by
  have hAu : A.Factors (HomologicalComplex.cyclesMap f n) := by
    rw [hA, pullback_factors_iff, HomologicalComplex.cyclesMap_i]
    exact Subobject.factors_of_factors_right _ (Subobject.mk_factors_self _)
  obtain ⟨w, hw⟩ := CochainComplex.exists_comp_cyclesMap_eq f n A.arrow
    ((pullback_factors_iff _ _ A.arrow).1 (by rw [← hA]; exact Subobject.factors_self A))
  have : IsSplitEpi w := IsSplitEpi.mk' ⟨A.factorThru _ hAu, by
    rw [← cancel_mono (HomologicalComplex.cyclesMap f n), Category.assoc, hw,
      A.factorThru_arrow, Category.id_comp]⟩
  refine ⟨w ≫ L.homologyπ n ≫ factorThruImage _, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, image.fac, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, hw]

/-- A subobject of the boundaries lifts to the cycles, and the lift is zero in the homology. -/
lemma CochainComplex.exists_comp_iCycles_eq_arrow_of_le_imageSubobject {X : CochainComplex C ℤ}
    {n : ℤ} {D : Subobject (X.X n)} (hD : D ≤ imageSubobject (X.d (n - 1) n)) :
    ∃ l : (D : C) ⟶ X.cycles n, l ≫ X.iCycles n = D.arrow ∧ l ≫ X.homologyπ n = 0 := by
  have hIm : (imageSubobject (X.d (n - 1) n)).arrow ≫ X.d n (n + 1) = 0 :=
    imageSubobject_arrow_comp_eq_zero (X.d_comp_d _ _ _)
  obtain ⟨l₀, hl₀⟩ := exists_comp_iCycles_eq _ hIm
  have hl₀π : l₀ ≫ X.homologyπ n = 0 := by
    have hfac : factorThruImageSubobject (X.d (n - 1) n) ≫ l₀ = X.toCycles (n - 1) n := by
      rw [← cancel_mono (X.iCycles n), Category.assoc, hl₀, imageSubobject_arrow_comp,
        HomologicalComplex.toCycles_i]
    rw [← cancel_epi (factorThruImageSubobject (X.d (n - 1) n)), comp_zero, ← Category.assoc,
      hfac, HomologicalComplex.toCycles_comp_homologyπ]
  exact ⟨Subobject.ofLE _ _ hD ≫ l₀, by rw [Category.assoc, hl₀, Subobject.ofLE_arrow], by
    rw [Category.assoc, hl₀π, comp_zero]⟩

end Cycles

section SubobjectsAndQuotients

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The composition of an epimorphism with `g` has the same image as `g`. -/
private lemma imageSubobject_epi_comp {X I Y : C} (e : X ⟶ I) [Epi e] (g : I ⟶ Y) :
    imageSubobject (e ≫ g) = imageSubobject g := by
  refine le_antisymm (imageSubobject_comp_le e g) ?_
  have h0 : (imageSubobject (e ≫ g)).Factors (e ≫ g) := by
    simpa using imageSubobject_factors_comp_self (e ≫ g) (𝟙 X)
  exact imageSubobject_le g _
    (Subobject.factorThru_arrow _ _ (Subobject.factors_of_epi_comp _ _ h0))

/-- If `u` factors through `S`, then `u ≫ f` factors through the image of `S`. -/
lemma CategoryTheory.Subobject.exists_factors {X Y : C} (f : X ⟶ Y) {S : Subobject X} {T : C}
    {u : T ⟶ X} (h : S.Factors u) : ((Subobject.exists f).obj S).Factors (u ≫ f) := by
  rw [Subobject.exists_eq_imageSubobject, ← Subobject.factorThru_arrow _ _ h, Category.assoc]
  exact imageSubobject_factors_comp_self _ _

/-- If `g ≫ f` factors through the image of `U`, then `g` factors through `U + Ker(f)`. -/
lemma CategoryTheory.Subobject.factors_sup_kernelSubobject {X Y W : C} (f : X ⟶ Y) (U : Subobject X)
    (g : W ⟶ X) (h : ((Subobject.exists f).obj U).Factors (g ≫ f)) :
    (U ⊔ kernelSubobject f).Factors g := by
  rw [Subobject.exists_eq_imageSubobject, Subobject.imageSubobject_factors_iff] at h
  obtain ⟨T, z, _, x, hx⟩ := h
  refine Subobject.factors_of_epi_comp z g ?_
  rw [show z ≫ g = (z ≫ g - x ≫ U.arrow) + x ≫ U.arrow by abel]
  refine Subobject.factors_add _ _ (Subobject.sup_factors_of_factors_right ?_)
    (Subobject.sup_factors_of_factors_left (Subobject.factors_comp_arrow x))
  exact kernelSubobject_factors f _ (by rw [Preadditive.sub_comp, Category.assoc, Category.assoc,
    hx, sub_self])

/-- The kernel of the cokernel of `t` is the image of `t`. -/
private lemma kernelSubobject_eq_imageSubobject_of_isColimit {W X Y : C} (t : W ⟶ X) (π : X ⟶ Y)
    (hw : t ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hw)) :
    kernelSubobject π = imageSubobject t := by
  refine le_antisymm (Subobject.le_of_factors ?_) (image_le_kernel t π hw)
  have h0 : (kernelSubobject π).arrow ≫ Cofork.π (CokernelCofork.ofπ π hw) = 0 :=
    kernelSubobject_arrow_comp π
  obtain ⟨A', z, hz, x, fac⟩ :=
    (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements hc _).1 h0
  refine Subobject.factors_of_epi_comp z _ ?_
  rw [fac]
  exact imageSubobject_factors_comp_self t x

/-- If `A₀ ⟶ Z ⟶ Z/W` is an epimorphism, then `Z` is the sum of the image of `A₀` and `W`. -/
private lemma le_sup_imageSubobject_of_epi {X A₀ : C} {Z W : Subobject X} (hWZ : W ≤ Z)
    (a : A₀ ⟶ (Z : C)) (hepi : Epi (a ≫ cokernel.π (Subobject.ofLE W Z hWZ))) :
    Z ≤ imageSubobject (a ≫ Z.arrow) ⊔ W := by
  have h : imageSubobject a ⊔ imageSubobject (Subobject.ofLE W Z hWZ) = ⊤ := by
    rw [Abelian.Subobject.imageSubobject_eq_kernelSubobject (Subobject.ofLE W Z hWZ),
      ← Abelian.Subobject.pullback_exists_eq_sup, ← Subobject.imageSubobject_comp_eq_exists,
      Subobject.imageSubobject_eq_top_of_epi, Subobject.pullback_top]
  have h' := congrArg (Subobject.exists Z.arrow).obj h
  rw [(Subobject.existsPullbackAdj Z.arrow).gc.l_sup, ← Subobject.imageSubobject_comp_eq_exists,
    ← Subobject.imageSubobject_comp_eq_exists, Subobject.ofLE_arrow, imageSubobject_mono W.arrow,
    Subobject.mk_arrow, Subobject.exists_obj_top, imageSubobject_mono Z.arrow,
    Subobject.mk_arrow] at h'
  exact h'.ge

/-- If `b ≫ m = g` with a monomorphism `m` whose image is that of `g`, then `b` is an
epimorphism. -/
private lemma epi_of_fac_of_mk_eq_imageSubobject {A₀ I Y : C} {b : A₀ ⟶ I} {m : I ⟶ Y} [Mono m]
    {g : A₀ ⟶ Y} (hb : b ≫ m = g) (h : Subobject.mk m = imageSubobject g) : Epi b := by
  have h' : imageSubobject b = ⊤ := by
    rw [← Subobject.pullback_exists_eq_self_of_mono m (imageSubobject b),
      ← Subobject.imageSubobject_comp_eq_exists, hb, ← h, Subobject.pullback_self]
  have : IsIso (image.ι b) := (Subobject.isIso_iff_mk_eq_top _).2 h'
  rw [← image.fac b]
  exact epi_comp _ _

/-- If `i ≫ t = s` for monomorphisms `s` and `t`, then `x` is zero in the cokernel of `i` if and
only if `x ≫ t` factors through `s`. -/
private lemma comp_cokernel_π_eq_zero_iff_mk_factors {S T X R : C} {i : S ⟶ T} {t : T ⟶ X} [Mono t]
    {s : S ⟶ X} [Mono s] (h : i ≫ t = s) (x : R ⟶ T) :
    x ≫ cokernel.π i = 0 ↔ (Subobject.mk s).Factors (x ≫ t) := by
  have : Mono i := mono_of_mono_fac h
  constructor
  · intro hx
    exact ⟨Abelian.monoLift i x hx, (congrArg (Abelian.monoLift i x hx ≫ ·) h.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) (Abelian.monoLift_comp i x hx)))⟩
  · rintro ⟨(u : R ⟶ S), (hu : u ≫ s = x ≫ t)⟩
    have hu' : u ≫ i = x := by rw [← cancel_mono t, Category.assoc, h, hu]
    rw [← hu', Category.assoc, cokernel.condition, comp_zero]

end SubobjectsAndQuotients

section Correspondence

variable {C : Type u} [Category.{v} C] [Abelian C] {Y X H : C}
  (w : Y ⟶ X) [Mono w] (π : Y ⟶ H) [Epi π]

/-- The subobjects of the quotient `H` of `Y` are ordered as their inverse images in `X`. -/
private lemma exists_pullback_le_iff (S S' : Subobject H) :
    (Subobject.exists w).obj ((Subobject.pullback π).obj S) ≤
      (Subobject.exists w).obj ((Subobject.pullback π).obj S') ↔ S ≤ S' := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Subobject.exists w).monotone ((Subobject.pullback π).monotone h)⟩
  have h' := (Subobject.pullback w).monotone h
  rwa [Subobject.pullback_exists_eq_self_of_mono, Subobject.pullback_exists_eq_self_of_mono,
    Abelian.Subobject.pullback_le_pullback_iff_of_epi] at h'

omit [Mono w] [Epi π] in
/-- The inverse image in `X` of a subobject of `H` contains that of zero. -/
private lemma exists_kernelSubobject_le_exists_pullback (S : Subobject H) :
    (Subobject.exists w).obj (kernelSubobject π)
      ≤ (Subobject.exists w).obj ((Subobject.pullback π).obj S) := by
  rw [← Subobject.pullback_bot]
  exact (Subobject.exists w).monotone ((Subobject.pullback π).monotone bot_le)

omit [Epi π] in
/-- The inverse image in `X` of the quotient `H` of `Y` is `Y`. -/
private lemma exists_pullback_top :
    (Subobject.exists w).obj ((Subobject.pullback π).obj (⊤ : Subobject H)) = Subobject.mk w := by
  rw [Subobject.pullback_top, Subobject.exists_obj_top, imageSubobject_mono]

omit [Epi π] in
/-- A subobject of `X` between the image of `Ker(π)` and `Y` is the inverse image of a subobject of
`H`. -/
private lemma exists_eq_exists_pullback {T : Subobject X}
    (h : (Subobject.exists w).obj (kernelSubobject π) ≤ T) (h' : T ≤ Subobject.mk w) :
    ∃ S : Subobject H, (Subobject.exists w).obj ((Subobject.pullback π).obj S) = T := by
  refine ⟨(Subobject.exists π).obj ((Subobject.pullback w).obj T), ?_⟩
  rw [Abelian.Subobject.pullback_exists_eq_sup, (Subobject.existsPullbackAdj w).gc.l_sup,
    Subobject.exists_pullback_eq_inf_of_mono, inf_eq_left.2 h', sup_eq_left.2 h]

/-- Let `T i` be the inverse images in `X` of the subobjects `G i` of `H`. The greatest lower bound
of the `G i` is zero if and only if that of the `T i` is the image of `Ker(π)`. -/
lemma CategoryTheory.Subobject.isGLB_bot_iff_isGLB_exists_kernelSubobject {ι : Type*} [Nonempty ι]
    (G : ι → Subobject H) (T : ι → Subobject X)
    (hT : ∀ i, T i = (Subobject.exists w).obj ((Subobject.pullback π).obj (G i))) :
    IsGLB (Set.range G) ⊥ ↔
      IsGLB (Set.range T) ((Subobject.exists w).obj (kernelSubobject π)) := by
  have hJ (i) : (Subobject.exists w).obj (kernelSubobject π) ≤ T i := by
    rw [hT i]; exact exists_kernelSubobject_le_exists_pullback w π _
  constructor
  · intro h
    refine ⟨by rintro _ ⟨i, rfl⟩; exact hJ i, fun U hU ↦ ?_⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hU₀ : T i₀ ≤ Subobject.mk w := by
      rw [hT i₀, ← exists_pullback_top w π, exists_pullback_le_iff]; exact le_top
    obtain ⟨S, hS⟩ := exists_eq_exists_pullback w π
      (le_sup_right : _ ≤ U ⊔ (Subobject.exists w).obj (kernelSubobject π))
      ((sup_le (hU ⟨i₀, rfl⟩) (hJ i₀)).trans hU₀)
    have hS' : S ≤ ⊥ := h.2 (by
      rintro _ ⟨i, rfl⟩
      rw [← exists_pullback_le_iff w π, hS, ← hT i]
      exact sup_le (hU ⟨i, rfl⟩) (hJ i))
    rw [← exists_pullback_le_iff w π, hS, Subobject.pullback_bot] at hS'
    exact le_sup_left.trans hS'
  · refine fun h ↦ ⟨fun _ _ ↦ bot_le, fun S hS ↦ ?_⟩
    rw [← exists_pullback_le_iff w π, Subobject.pullback_bot]
    refine h.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [hT i, exists_pullback_le_iff]
    exact hS ⟨i, rfl⟩

/-- Let `T i` be the inverse images in `X` of the subobjects `G i` of `H`. The least upper bound of
the `G i` is `H` if and only if that of the `T i` is `Y`. -/
lemma CategoryTheory.Subobject.isLUB_top_iff_isLUB_mk {ι : Type*} [Nonempty ι]
    (G : ι → Subobject H) (T : ι → Subobject X)
    (hT : ∀ i, T i = (Subobject.exists w).obj ((Subobject.pullback π).obj (G i))) :
    IsLUB (Set.range G) ⊤ ↔ IsLUB (Set.range T) (Subobject.mk w) := by
  have hY (i) : T i ≤ Subobject.mk w := by
    rw [hT i, ← exists_pullback_top w π, exists_pullback_le_iff]; exact le_top
  constructor
  · intro h
    refine ⟨by rintro _ ⟨i, rfl⟩; exact hY i, fun U hU ↦ ?_⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hJ : (Subobject.exists w).obj (kernelSubobject π) ≤ T i₀ := by
      rw [hT i₀]; exact exists_kernelSubobject_le_exists_pullback w π _
    obtain ⟨S, hS⟩ := exists_eq_exists_pullback w π
      (hJ.trans (_root_.le_inf (hU ⟨i₀, rfl⟩) (hY i₀))) _root_.inf_le_right
    have hS' : ⊤ ≤ S := h.2 (by
      rintro _ ⟨i, rfl⟩
      rw [← exists_pullback_le_iff w π, hS, ← hT i]
      exact _root_.le_inf (hU ⟨i, rfl⟩) (hY i))
    rw [← exists_pullback_le_iff w π, hS, exists_pullback_top] at hS'
    exact hS'.trans _root_.inf_le_left
  · refine fun h ↦ ⟨fun _ _ ↦ le_top, fun S hS ↦ ?_⟩
    rw [← exists_pullback_le_iff w π, exists_pullback_top]
    refine h.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [hT i, exists_pullback_le_iff]
    exact hS ⟨i, rfl⟩

end Correspondence

section InducedFiltration

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cycles in degree `n` are the kernel of the differential. -/
lemma CochainComplex.mk_iCycles (L : CochainComplex C ℤ) (n : ℤ) :
    Subobject.mk (L.iCycles n) = kernelSubobject (L.d n (n + 1)) := by
  refine le_antisymm (Subobject.mk_le_mk_of_comm
    (kernel.lift _ (L.iCycles n) (L.iCycles_d n (n + 1))) (kernel.lift_ι _ _ _)) ?_
  obtain ⟨t, ht⟩ := exists_comp_iCycles_eq (kernel.ι (L.d n (n + 1))) (kernel.condition _)
  exact Subobject.mk_le_mk_of_comm t ht

/-- For a monomorphism of complexes, the image of the cycles of the source are the cycles of the
target that lie in the source. -/
private lemma exists_obj_kernelSubobject_d {L M : CochainComplex C ℤ} (φ : L ⟶ M) (n : ℤ)
    [Mono (φ.f n)] [Mono (φ.f (n + 1))] :
    (Subobject.exists (φ.f n)).obj (kernelSubobject (L.d n (n + 1)))
      = Subobject.mk (φ.f n) ⊓ kernelSubobject (M.d n (n + 1)) := by
  rw [inf_comm,
    ← Subobject.exists_pullback_eq_inf_of_mono (φ.f n) (kernelSubobject (M.d n (n + 1))),
    Subobject.pullback_kernelSubobject, φ.comm n (n + 1), kernelSubobject_comp_mono]

/-- The kernel of the projection from the cycles to the homology is the image of the differential.
-/
private lemma kernelSubobject_homologyπ (L : CochainComplex C ℤ) (n : ℤ) :
    kernelSubobject (L.homologyπ n) = imageSubobject (L.toCycles (n - 1) n) :=
  kernelSubobject_eq_imageSubobject_of_isColimit _ _ (L.toCycles_comp_homologyπ (n - 1) n)
    (L.homologyIsCokernel (n - 1) n (by simp))

/-- The image in `L^n` of the kernel of the projection from the cycles to the homology is the
image of the differential. -/
lemma CochainComplex.exists_iCycles_kernelSubobject_homologyπ (L : CochainComplex C ℤ) (n : ℤ) :
    (Subobject.exists (L.iCycles n)).obj (kernelSubobject (L.homologyπ n))
      = imageSubobject (L.d (n - 1) n) := by
  rw [kernelSubobject_homologyπ, ← Subobject.imageSubobject_comp_eq_exists,
      HomologicalComplex.toCycles_i]

variable (K : FilteredObject (CochainComplex C ℤ) ℤᵒᵖ) (n : ℤ)

/-- The cycles of `F^{p'} K` are the cycles of `K` that lie in `F^{p'} K^n`. -/
private lemma imageSubobject_cyclesMap (p' : ℤ) :
    imageSubobject (HomologicalComplex.cyclesMap (K.filtration.ι.app (op p')) n)
      = (Subobject.pullback (K.X.iCycles n)).obj
          (Subobject.mk ((K.filtration.ι.app (op p')).f n)) := by
  have hc : HomologicalComplex.cyclesMap (K.filtration.ι.app (op p')) n ≫ K.X.iCycles n
      = (K.filtration.diagram.obj (op p')).iCycles n ≫ (K.filtration.ι.app (op p')).f n :=
    HomologicalComplex.cyclesMap_i _ _
  have key : (Subobject.exists (K.X.iCycles n)).obj
        (imageSubobject (HomologicalComplex.cyclesMap (K.filtration.ι.app (op p')) n))
      = (Subobject.exists (K.X.iCycles n)).obj ((Subobject.pullback (K.X.iCycles n)).obj
          (Subobject.mk ((K.filtration.ι.app (op p')).f n))) := by
    rw [← Subobject.imageSubobject_comp_eq_exists, hc, Subobject.imageSubobject_comp_eq_exists,
        imageSubobject_mono,
      CochainComplex.mk_iCycles, exists_obj_kernelSubobject_d,
      Subobject.exists_pullback_eq_inf_of_mono,
          CochainComplex.mk_iCycles]
    rfl
  rw [← Subobject.pullback_exists_eq_self_of_mono (K.X.iCycles n)
      (imageSubobject (HomologicalComplex.cyclesMap (K.filtration.ι.app (op p')) n)),
    key, Subobject.pullback_exists_eq_self_of_mono]

/-- The step `F^{p'} H^n(K)` is the image of the cycles that lie in `F^{p'} K^n`. -/
lemma CochainComplex.mk_image_ι_homologyMap (p' : ℤ) :
    Subobject.mk (image.ι (HomologicalComplex.homologyMap (K.filtration.ι.app (op p')) n))
      = (Subobject.exists (K.X.homologyπ n)).obj ((Subobject.pullback (K.X.iCycles n)).obj
          (Subobject.mk ((K.filtration.ι.app (op p')).f n))) := by
  have hn : (K.filtration.diagram.obj (op p')).homologyπ n ≫
      HomologicalComplex.homologyMap (K.filtration.ι.app (op p')) n
      = HomologicalComplex.cyclesMap (K.filtration.ι.app (op p')) n ≫ K.X.homologyπ n :=
    HomologicalComplex.homologyπ_naturality _ _
  rw [← imageSubobject_cyclesMap, ← Subobject.imageSubobject_comp_eq_exists, ← hn]
  exact (imageSubobject_epi_comp _ _).symm

/-- The inverse image of `F^{p'} H^n(K)` in `K^n` is `Ker(d) ∩ F^{p'} K^n + Im(d)`. -/
@[stacks 012R]
lemma CochainComplex.exists_iCycles_pullback_homologyπ_image (F : ℤ → ∀ m : ℤ, Subobject (K.X.X m))
    (hF : ∀ p' m : ℤ, F p' m = Subobject.mk ((K.filtration.ι.app (op p')).f m)) (p' : ℤ) :
    (Subobject.exists (K.X.iCycles n)).obj ((Subobject.pullback (K.X.homologyπ n)).obj
        (Subobject.mk (image.ι (HomologicalComplex.homologyMap
          (K.filtration.ι.app (op p')) n))))
      = kernelSubobject (K.X.d n (n + 1)) ⊓ F p' n ⊔ imageSubobject (K.X.d (n - 1) n) := by
  rw [CochainComplex.mk_image_ι_homologyMap, Abelian.Subobject.pullback_exists_eq_sup,
    (Subobject.existsPullbackAdj (K.X.iCycles n)).gc.l_sup,
        Subobject.exists_pullback_eq_inf_of_mono, inf_comm,
    CochainComplex.exists_iCycles_kernelSubobject_homologyπ, CochainComplex.mk_iCycles, hF p' n]

end InducedFiltration

section Comparison

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cycles that lie in `Fp`, as a subobject of `L^n`, are `Ker(d) ∩ Fp`. -/
lemma CochainComplex.mk_arrow_comp_iCycles {L : CochainComplex C ℤ} {n : ℤ}
    {Fp : Subobject (L.X n)} {A : Subobject (L.cycles n)}
    (hA : A = (Subobject.pullback (L.iCycles n)).obj Fp) :
    Subobject.mk (A.arrow ≫ L.iCycles n) = kernelSubobject (L.d n (n + 1)) ⊓ Fp := by
  rw [← imageSubobject_mono, ← Subobject.exists_eq_imageSubobject, hA,
    Subobject.exists_pullback_eq_inf_of_mono, inf_comm, CochainComplex.mk_iCycles]

/-- The image in `H^n(L)` of the cycles that lie in `F` contains the class of a cycle `y` if and
only if `y` lies in `Ker(d) ∩ F + Im(d)`. -/
private lemma exists_homologyπ_factors_iff (L : CochainComplex C ℤ) (n : ℤ) (F : Subobject (L.X n))
    {R : C} (y : R ⟶ L.cycles n) :
    ((Subobject.exists (L.homologyπ n)).obj ((Subobject.pullback (L.iCycles n)).obj F)).Factors
        (y ≫ L.homologyπ n) ↔
      (kernelSubobject (L.d n (n + 1)) ⊓ F ⊔ imageSubobject (L.d (n - 1) n)).Factors
        (y ≫ L.iCycles n) := by
  rw [← pullback_factors_iff, Abelian.Subobject.pullback_exists_eq_sup,
    ← Subobject.pullback_exists_eq_self_of_mono (L.iCycles n) (_ ⊔ _), pullback_factors_iff,
    (Subobject.existsPullbackAdj (L.iCycles n)).gc.l_sup, Subobject.exists_pullback_eq_inf_of_mono,
    inf_comm F, CochainComplex.exists_iCycles_kernelSubobject_homologyπ, CochainComplex.mk_iCycles]

variable (L : CochainComplex C ℤ) (n : ℤ) {Fp Fp1 : Subobject (L.X n)} {A : Subobject (L.cycles n)}
  {G G' : C} {m : G ⟶ L.homology n} [Mono m] {m' : G' ⟶ L.homology n} [Mono m']
  {ιm : G' ⟶ G} {b : (A : C) ⟶ G}

/-- Let `G` and `G'` be the images in `H^n(L)` of the cycles in `Fp` and in `Fp1`. The class of a
cycle in `G/G'` is zero if and only if the cycle lies in `Ker(d) ∩ Fp1 + Im(d)`. -/
private lemma comp_cokernel_π_gr_eq_zero_iff
    (hm' : Subobject.mk m' = (Subobject.exists (L.homologyπ n)).obj
      ((Subobject.pullback (L.iCycles n)).obj Fp1)) (hι : ιm ≫ m = m')
    (hb : b ≫ m = A.arrow ≫ L.homologyπ n) {R : C} (k : R ⟶ (A : C)) :
    k ≫ b ≫ cokernel.π ιm = 0 ↔
      (kernelSubobject (L.d n (n + 1)) ⊓ Fp1 ⊔ imageSubobject (L.d (n - 1) n)).Factors
        (k ≫ A.arrow ≫ L.iCycles n) := by
  rw [← Category.assoc, comp_cokernel_π_eq_zero_iff_mk_factors hι, Category.assoc, hb, hm',
    ← Category.assoc, exists_homologyπ_factors_iff, Category.assoc]

/-- Let `L` be a complex with subobjects `Fp1 ≤ Fp` of `L^n`, and let `G` and `G'` be the images in
`H^n(L)` of the cycles in `Fp` and in `Fp1`. If `N = Ker(d) ∩ Fp + D` and
`Ker(d) ∩ D = Ker(d) ∩ Fp1 + Im(d) ∩ Fp`, then `N/D` is `G/G'`, compatibly with the maps from the
cycles in `Fp`. -/
lemma CochainComplex.exists_iso_cokernel_gr_homology (hFp : Fp1 ≤ Fp)
    (hA : A = (Subobject.pullback (L.iCycles n)).obj Fp) {N D : Subobject (L.X n)} (h : D ≤ N)
    (hN : N ≤ kernelSubobject (L.d n (n + 1)) ⊓ Fp ⊔ D)
    (hD : kernelSubobject (L.d n (n + 1)) ⊓ D =
      kernelSubobject (L.d n (n + 1)) ⊓ Fp1 ⊔ imageSubobject (L.d (n - 1) n) ⊓ Fp)
    (hm' : Subobject.mk m' = (Subobject.exists (L.homologyπ n)).obj
      ((Subobject.pullback (L.iCycles n)).obj Fp1)) (hι : ιm ≫ m = m')
    (a : (A : C) ⟶ (N : C)) (ha : a ≫ N.arrow = A.arrow ≫ L.iCycles n)
    [Epi b] (hb : b ≫ m = A.arrow ≫ L.homologyπ n) :
    ∃ e : cokernel (Subobject.ofLE D N h) ≅ cokernel ιm,
      a ≫ cokernel.π (Subobject.ofLE D N h) ≫ e.hom = b ≫ cokernel.π ιm := by
  have hA' := CochainComplex.mk_arrow_comp_iCycles hA
  have : Mono (a ≫ N.arrow) := by rw [ha]; infer_instance
  have : Epi (a ≫ cokernel.π (Subobject.ofLE D N h)) :=
    Subobject.epi_comp_cokernel_π _ (Subobject.ofLE_arrow h) a
      (by simp only [ha, hA']; exact hN) le_rfl
  have : Epi (b ≫ cokernel.π ιm) := epi_comp _ _
  have key {R : C} (k : R ⟶ (A : C)) :
      k ≫ a ≫ cokernel.π (Subobject.ofLE D N h) = 0 ↔ k ≫ b ≫ cokernel.π ιm = 0 := by
    have hk : (kernelSubobject (L.d n (n + 1)) ⊓ Fp).Factors (k ≫ A.arrow ≫ L.iCycles n) := by
      rw [← hA']; exact Subobject.factors_of_factors_right k (Subobject.mk_factors_self _)
    rw [comp_cokernel_π_gr_eq_zero_iff L n hm' hι hb, ← Category.assoc,
      Subobject.comp_cokernel_π_eq_zero_iff _ (Subobject.ofLE_arrow h), Category.assoc, ha]
    refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
    · refine Subobject.factors_of_le _ ?_ ((Subobject.inf_factors _).2 ⟨hk, h'⟩)
      exact (inf_le_inf_right _ inf_le_left).trans (hD.le.trans (sup_le_sup_left inf_le_left _))
    · refine Subobject.factors_of_le _ ?_ ((Subobject.inf_factors _).2 ⟨h', hk⟩)
      exact (inf_le_inf_left _ inf_le_right).trans
        ((sup_inf_le_assoc_of_le _ (inf_le_right.trans hFp)).trans (hD.ge.trans inf_le_right))
  obtain ⟨e, he⟩ := Subobject.exists_iso_of_epi_of_kernel
    (a ≫ cokernel.π (Subobject.ofLE D N h)) (b ≫ cokernel.π ιm)
    ((key _).1 (kernel.condition _)) ((key _).2 (kernel.condition _))
  exact ⟨e, by rw [← Category.assoc]; exact he⟩

/-- For `Fp`, `Fp1`, `G` and `G'` as before, let `B ≤ Im(d) ∩ Fp + Fp1` with `Fp1 ≤ B` and
`Ker(d) ∩ Fp + Fp1 ≤ Z`. If `Z/(B ∩ Z)` is `G/G'`, compatibly with the maps from the cycles in `Fp`,
then these inclusions are equalities. -/
private lemma eq_and_eq_of_iso_cokernel_gr_homology
    (hA : A = (Subobject.pullback (L.iCycles n)).obj Fp) {N D Z B : Subobject (L.X n)}
    (hN : N = kernelSubobject (L.d n (n + 1)) ⊓ Fp ⊔ Fp1)
    (hD : D = imageSubobject (L.d (n - 1) n) ⊓ Fp ⊔ Fp1)
    (hDN : D ≤ N) (hNZ : N ≤ Z) (hBD : B ≤ D) (hFB : Fp1 ≤ B)
    (hm' : Subobject.mk m' = (Subobject.exists (L.homologyπ n)).obj
      ((Subobject.pullback (L.iCycles n)).obj Fp1)) (hι : ιm ≫ m = m')
    (a : (A : C) ⟶ (Z : C)) (ha : a ≫ Z.arrow = A.arrow ≫ L.iCycles n)
    [Epi b] (hb : b ≫ m = A.arrow ≫ L.homologyπ n)
    (e : cokernel (Subobject.ofLE (B ⊓ Z) Z inf_le_right) ≅ cokernel ιm)
    (he : a ≫ cokernel.π (Subobject.ofLE (B ⊓ Z) Z inf_le_right) ≫ e.hom = b ≫ cokernel.π ιm) :
    Z = N ∧ B = D := by
  have hA' := CochainComplex.mk_arrow_comp_iCycles hA
  have he' : a ≫ cokernel.π (Subobject.ofLE (B ⊓ Z) Z inf_le_right) =
      (b ≫ cokernel.π ιm) ≫ e.inv := by
    rw [← he, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  constructor
  · refine le_antisymm ?_ hNZ
    have h := le_sup_imageSubobject_of_epi (inf_le_right : B ⊓ Z ≤ Z) a
      (by rw [he']; exact epi_comp _ _)
    rw [ha, imageSubobject_mono, hA'] at h
    exact h.trans (sup_le (hN ▸ le_sup_left) (inf_le_left.trans (hBD.trans hDN)))
  · refine le_antisymm hBD ?_
    rw [hD]
    refine sup_le ?_ hFB
    have hIK : imageSubobject (L.d (n - 1) n) ≤ kernelSubobject (L.d n (n + 1)) :=
      image_le_kernel _ _ (L.d_comp_d _ _ _)
    obtain ⟨(k : _ ⟶ (A : C)), (hk : k ≫ A.arrow ≫ L.iCycles n = _)⟩ :
        (Subobject.mk (A.arrow ≫ L.iCycles n)).Factors
        (imageSubobject (L.d (n - 1) n) ⊓ Fp).arrow := by
      rw [hA']; exact Subobject.factors_of_le _ (inf_le_inf_right _ hIK) (Subobject.factors_self _)
    have h := (comp_cokernel_π_gr_eq_zero_iff L n hm' hι hb k).2 (by
      rw [hk]
      exact Subobject.factors_of_le _ (inf_le_left.trans le_sup_right) (Subobject.factors_self _))
    have h' : (k ≫ a) ≫ cokernel.π (Subobject.ofLE (B ⊓ Z) Z inf_le_right) = 0 := by
      rw [Category.assoc, he', ← Category.assoc, h, zero_comp]
    rw [Subobject.comp_cokernel_π_eq_zero_iff _ (Subobject.ofLE_arrow _), Category.assoc, ha,
      hk] at h'
    exact (Subobject.le_of_factors h').trans inf_le_left

end Comparison

/-- The image of `H^n(F^{p+1} K) ⟶ H^n(F^p K) ⟶ H^n(K)` is the image of the cycles in
`F^{p+1} K^n`. -/
private lemma mk_image_ι_gr_homologyMap {C : Type u} [Category.{v} C] [Abelian C]
    (K : FilteredObject (CochainComplex C ℤ) ℤᵒᵖ) (p n : ℤ) {F : ℤ → ∀ m : ℤ, Subobject (K.X.X m)}
    (hF : ∀ p' m : ℤ, F p' m = Subobject.mk ((K.filtration.ι.app (op p')).f m)) :
    Subobject.mk (image.ι (HomologicalComplex.homologyMap (K.filtration.diagram.map
        (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n ≫
        HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)) =
      (Subobject.exists (K.X.homologyπ n)).obj
        ((Subobject.pullback (K.X.iCycles n)).obj (F (p + 1) n)) := by
  rw [← HomologicalComplex.homologyMap_comp, K.filtration.diagram_map_comp_ι_app,
    CochainComplex.mk_image_ι_homologyMap K n (p + 1), ← hF]

/-- The step `F^{p+1} K^n` of a filtered complex lies in `F^p K^n`. -/
private lemma mk_filtration_succ_le {C : Type u} [Category.{v} C] [Abelian C]
    (K : FilteredObject (CochainComplex C ℤ) ℤᵒᵖ) (p n : ℤ) :
    Subobject.mk ((K.filtration.ι.app (op (p + 1))).f n) ≤
      Subobject.mk ((K.filtration.ι.app (op p)).f n) := by
  let i : (p : ℤ) ⟶ p + 1 := homOfLE (Int.le_add_one le_rfl)
  exact Subobject.mk_le_mk_of_comm ((K.filtration.diagram.map i.op).f n)
    (HomologicalComplex.congr_hom (K.filtration.diagram_map_comp_ι_app i.op) n)

/-- Weak convergence in one bidegree: the quotient `Z_∞/(B_∞ ∩ Z_∞)` is `gr^p H^n(K)`, compatibly
with the maps from `Ker(d) ∩ F^p K^n`, if and only if `Z_∞ = Ker(d) ∩ F^p K^n + F^{p+1} K^n` and
`B_∞ = Im(d) ∩ F^p K^n + F^{p+1} K^n`. -/
lemma CochainComplex.exists_iso_gr_homology_iff {C : Type u} [Category.{v} C] [Abelian C]
    (K : FilteredObject (CochainComplex C ℤ) ℤᵒᵖ) (p n : ℤ)
    (F : ℤ → ∀ m : ℤ, Subobject (K.X.X m))
    (hF : ∀ p' m : ℤ, F p' m = Subobject.mk ((K.filtration.ι.app (op p')).f m))
    (A : Subobject (K.X.cycles n))
    (hA : A = (Subobject.pullback (K.X.iCycles n)).obj (F p n))
    (N D : Subobject (K.X.X n))
    (hN : N = kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n)
    (hD : D = imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n)
    (Z B : Subobject (K.X.X n))
    (hZ : IsGLB (Set.range fun r : ℕ ↦
      F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔ F (p + 1) n) Z)
    (hB : IsLUB (Set.range fun r : ℕ ↦
      F p n ⊓ (Subobject.«exists» (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔ F (p + 1) n) B)
    (a : (A : C) ⟶ (Z : C)) (ha : a ≫ Z.arrow = A.arrow ≫ K.X.iCycles n)
    (b : (A : C) ⟶ image (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (hb : b ≫ image.ι (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n) =
      A.arrow ≫ K.X.homologyπ n) :
    (∃ e : cokernel (Subobject.ofLE (B ⊓ Z) Z inf_le_right) ≅
          cokernel (image.preComp
            (HomologicalComplex.homologyMap (K.filtration.diagram.map
              (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
            (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)),
        a ≫ cokernel.π (Subobject.ofLE (B ⊓ Z) Z inf_le_right) ≫ e.hom =
          b ≫ cokernel.π (image.preComp
            (HomologicalComplex.homologyMap (K.filtration.diagram.map
              (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
            (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))) ↔
      Z = N ∧ B = D := by
  have hBD : B ≤ D := hD ▸ Subobject.isLUB_le_imageSubobject_inf_sup hB
  have hNZ : N ≤ Z := hZ.2 <| by
    rintro s ⟨r, rfl⟩
    rw [hN]
    exact sup_le_sup_right (le_inf inf_le_right (inf_le_left.trans
      (Subobject.kernelSubobject_le_pullback _ _))) _
  have hIK : imageSubobject (K.X.d (n - 1) n) ≤ kernelSubobject (K.X.d n (n + 1)) :=
    image_le_kernel _ _ (K.X.d_comp_d _ _ _)
  have hDN : D ≤ N := by
    rw [hD, hN]
    exact sup_le_sup_right (inf_le_inf_right _ hIK) _
  have : Epi b := epi_of_fac_of_mk_eq_imageSubobject hb (by
    rw [CochainComplex.mk_image_ι_homologyMap, ← hF p n, ← hA, Subobject.exists_eq_imageSubobject])
  constructor
  · rintro ⟨e, he⟩
    exact eq_and_eq_of_iso_cokernel_gr_homology K.X n hA hN hD hDN hNZ hBD
      (le_sup_right.trans (hB.1 ⟨0, rfl⟩)) (mk_image_ι_gr_homologyMap K p n hF)
      (image.preComp_ι _ _) a ha hb e he
  · rintro ⟨rfl, rfl⟩
    have hFN : F (p + 1) n ≤ Z := hN ▸ le_sup_right
    have hFB : F (p + 1) n ≤ B := hD ▸ le_sup_right
    refine CochainComplex.exists_iso_cokernel_gr_homology K.X n
      (by rw [hF, hF]; exact mk_filtration_succ_le K p n) hA inf_le_right
      (hN.le.trans (sup_le_sup_left (le_inf hFB hFN) _)) ?_
      (mk_image_ι_gr_homologyMap K p n hF) (image.preComp_ι _ _) a ha hb
    rw [inf_eq_left.2 hDN, hD, inf_comm, sup_inf_assoc_of_le _ (inf_le_left.trans hIK), sup_comm,
      inf_comm (F (p + 1) n)]
