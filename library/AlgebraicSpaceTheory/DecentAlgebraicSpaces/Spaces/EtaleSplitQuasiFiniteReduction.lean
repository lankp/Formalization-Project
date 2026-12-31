/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSplitQuasiFiniteReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules,
docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresQuasiFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Contains
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericallyFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSeparatedFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.Decomposition

/-!
# Reduction of the étale splitting of quasi-finite morphisms to schemes

Let `f : X ⟶ Y` be a separated morphism of algebraic spaces, locally of finite type, and let `x₁,
…, x_n` be points of `X` over `y` at which `f` is quasi-finite.  After an étale base change of `Y`
there is an open and closed part of `X` that is finite over `Y` and contains the points over the
`xᵢ` (Stacks 082H).  This module has the steps of the proof that lead to the statement for schemes,
Stacks 02LN.

## Main results

* `AlgebraicGeometry.Space.exists_affine_etale_neighbourhood_finite_fibrePoints`: `Y` may be
  replaced by an affine étale neighborhood of `y` such that finitely many points of the base
  change of `X` lie over the `xᵢ`.
* `AlgebraicGeometry.Space.exists_affine_chart_isolated_fibre_points`: there is an affine étale
  chart of `X` such that the points over the `xᵢ` are finitely many and isolated in their fiber.
* `AlgebraicGeometry.Space.exists_etaleNeighbourhood_decomposition_of_isQuasiFiniteAt`: over an
  elementary étale neighborhood of `y` this chart is a sum of schemes that are finite over the
  base and one that misses the points.
* `AlgebraicGeometry.Space.exists_affine_siteObject_of_etaleNeighborhood`: the neighborhood may be
  taken affine and in the site.

## References

* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
* [Stacks Project, Tag 02LN](https://stacks.math.columbia.edu/tag/02LN)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Reduction to an affine base -/

/-- Let `f : X ⟶ Y` be locally of finite type and `x₁, …, x_n` points of `X` over `y` at which `f`
is quasi-finite. Let `f` be quasi-compact or `Y` decent.  Then there are an étale morphism `Y₀ ⟶ Y`
from an affine scheme and a point `u` of `Y₀` over `y` such that only finitely many points of `Y₀
×_Y X` lie over `u` and over one of the `xᵢ`. -/
theorem exists_affine_etale_neighbourhood_finite_fibrePoints
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (y : points B S hS Y) {n : ℕ} (x : Fin n → points B S hS X)
    (hx : ∀ i, pointsMap B S hS X f (x i) = y)
    (hft : IsLocallyOfFiniteType B S hS f)
    (hqf : ∀ i, IsQuasiFiniteAt B S hS f (x i))
    (hqc : IsQuasiCompact B S hS f ∨ IsDecentSpace B S hS Y) :
    ∃ (Y₀ : BigFppfOver B S hS) (g : yoneda.obj Y₀ ⟶ Y)
      (u : points B S hS (yoneda.obj Y₀)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Y₀) ∧
      IsEtale B S hS g ∧
      pointsMap B S hS (yoneda.obj Y₀) g u = y ∧
      {w : points B S hS (pullback g f) |
        pointsMap B S hS (pullback g f) (pullback.fst g f) w = u ∧
        ∃ i, pointsMap B S hS (pullback g f) (pullback.snd g f) w = x i}.Finite := by
  obtain ⟨Y₀, g, hY₀, hgE, u, hgu⟩ := exists_affine_etale_chart_at_point B S hS Y hY y
  refine ⟨Y₀, g, u, hY₀, isEtale_of_presheaf_etale B S hS hgE, hgu, ?_⟩
  let D : PointsFibresDiagram B S hS :=
    { W := pullback g f, Z := yoneda.obj Y₀, X := X, Y := Y
      W_isAlgebraicSpace :=
        isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS Y₀) hX hY
      Z_isAlgebraicSpace := isAlgebraicSpace_yoneda B S hS Y₀
      X_isAlgebraicSpace := hX, Y_isAlgebraicSpace := hY
      q := pullback.fst g f, p := pullback.snd g f, f := f, g := g
      isPullback := (IsPullback.of_hasPullback g f).flip }
  have hcompat : ∀ i, pointsMap B S hS D.X D.f (x i) = pointsMap B S hS D.Z D.g u :=
    fun i ↦ (hx i).trans hgu.symm
  have hfin : ∀ i, (fibrePoints D (x i) u (hcompat i)).Finite := by
    intro i
    rcases hqc with hqcf | hdec
    · exact finite_fibrePoints_of_isFiniteType_of_isQuasiFiniteAt D (x i) u
        (hcompat i) ⟨hft, hqcf⟩ (hqf i)
    · exact finite_fibrePoints_of_mono_of_isQuasiFiniteAt D (x i) u (hcompat i)
        (hdec.hasMonomorphicFieldRepresentative B S hS D.Y _)
        (isQuasiFiniteAt_of_isLocallyQuasiFinite B S hS D.Z_isAlgebraicSpace
          (isLocallyQuasiFinite_of_isEtale' B S hS
            (isEtale_of_presheaf_etale B S hS hgE)) u)
  exact (Set.finite_iUnion hfin).subset fun w ⟨hw1, i, hw2⟩ ↦ Set.mem_iUnion.2 ⟨i, hw2, hw1⟩

/-! ### Quasi-finiteness read off an étale chart -/

/-- Let `P ⟶ Y₀` be a morphism to a scheme, locally of finite type, and `Z ⟶ P` an étale morphism
from a scheme.  Then `P ⟶ Y₀` is quasi-finite at the image of a point `a` of `Z` if and only if `Z
⟶ Y₀` is quasi-finite at `a`. -/
theorem quasiFiniteAt_toScheme_map_of_chart
    {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hP : IsAlgebraicSpace B S hS P)
    {Y₀ Z : BigFppfOver B S hS}
    {k₁ : P ⟶ yoneda.obj Y₀} (hft : IsLocallyOfFiniteType B S hS k₁)
    (b : yoneda.obj Z ⟶ P)
    (hb : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    {τ : Z ⟶ Y₀} (hτ : yoneda.map τ = b ≫ k₁)
    (a : (BigFppfOver.toScheme B S hS).obj Z) :
    IsQuasiFiniteAt B S hS k₁
        (pointsMap B S hS (yoneda.obj Z) b ((pointsEquivScheme B S hS Z).symm a)) ↔
      AlgebraicGeometry.quasiFiniteAt ((BigFppfOver.toScheme B S hS).map τ) a := by
  rw [isQuasiFiniteAt_pointsMap_iff B S hS hP (isAlgebraicSpace_yoneda B S hS Y₀) hft hb
    (presheaf_etale_id B S hS Y₀) ((Category.comp_id _).trans hτ)]

/-! ### An affine chart with isolated points -/

/-- Let `P ⟶ Y₀` be a separated morphism to an affine scheme, locally of finite type, and let `w₁,
…, w_p` be points of `P` over a point `u` of `Y₀` at which it is quasi-finite.  Then there is an
étale morphism `Z ⟶ P` from an affine scheme whose image contains the `wⱼ`, such that the points
of `Z` over the `wⱼ` are finitely many, lie over `u` and are isolated in their fiber over `Y₀`. -/
theorem exists_affine_chart_isolated_fibre_points
    {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hP : IsAlgebraicSpace B S hS P)
    {Y₀ : BigFppfOver B S hS} (hY₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj Y₀))
    (k₁ : P ⟶ yoneda.obj Y₀) (hsep : IsSeparated B S hS k₁)
    (hft : IsLocallyOfFiniteType B S hS k₁)
    (u : points B S hS (yoneda.obj Y₀))
    {p : ℕ} (w : Fin p → points B S hS P)
    (hwu : ∀ j, pointsMap B S hS P k₁ (w j) = u)
    (hwqf : ∀ j, IsQuasiFiniteAt B S hS k₁ (w j)) :
    ∃ (Z : BigFppfOver B S hS) (b : yoneda.obj Z ⟶ P) (τ : Z ⟶ Y₀) (m : ℕ)
      (z : Fin m → ((BigFppfOver.toScheme B S hS).obj Z)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Z) ∧
      IsEtale B S hS b ∧
      yoneda.map τ = b ≫ k₁ ∧
      AlgebraicGeometry.LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map τ) ∧
      Function.Injective z ∧
      (∀ j, (BigFppfOver.toScheme B S hS).map τ (z j) = pointsToScheme B S hS Y₀ u) ∧
      (∀ j, IsOpen {((BigFppfOver.toScheme B S hS).map τ).asFiber (z j)}) ∧
      (∀ a : (BigFppfOver.toScheme B S hS).obj Z,
        a ∈ Set.range z ↔
          pointsMap B S hS (yoneda.obj Z) b ((pointsEquivScheme B S hS Z).symm a)
            ∈ Set.range w) ∧
      (∀ j, ∃ a : (BigFppfOver.toScheme B S hS).obj Z,
        pointsMap B S hS (yoneda.obj Z) b ((pointsEquivScheme B S hS Z).symm a) = w j) := by
  classical
  obtain ⟨Z, b, hZaff, hbE, hbhit⟩ :=
    exists_affine_etale_chart_at_finite_points B S hS P hP w
  obtain ⟨τ, hτ⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective (b ≫ k₁)
  have hτft : AlgebraicGeometry.LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map τ) :=
    locallyOfFiniteType_toScheme_map_of_chart B S hS hft b hbE hτ
  have hmem (a) : a ∈ pointsToScheme B S hS Z '' (pointsMap B S hS _ b ⁻¹' Set.range w) ↔
      pointsMap B S hS _ b ((pointsEquivScheme B S hS Z).symm a) ∈ Set.range w :=
    (Set.mem_image_equiv (f := pointsEquivScheme B S hS Z) (x := a) :)
  have hfin := finite_preimage_pointsMap_of_affine_etale_chart B S hS hY₀ hZaff hsep b
    (isEtale_of_presheaf_etale B S hS hbE) (Set.finite_range w)
  obtain ⟨m, z, hz, hzr⟩ := (hfin.image (pointsToScheme B S hS Z)).fin_param
  have hzw (j) := (hmem (z j)).1 (hzr ▸ Set.mem_range_self j)
  refine ⟨Z, b, τ, m, z, hZaff, isEtale_of_presheaf_etale B S hS hbE, hτ, hτft, hz, fun j ↦ ?_,
    fun j ↦ ?_, fun a ↦ by rw [hzr, hmem], fun j ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hzw j
    rw [← hwu i, hi, ← pointsMap_comp_apply, ← hτ, pointsToScheme_pointsMap_yoneda]
    exact congrArg _ ((pointsEquivScheme B S hS Z).apply_symm_apply (z j)).symm
  · obtain ⟨i, hi⟩ := hzw j
    exact AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.1
      ((quasiFiniteAt_toScheme_map_of_chart B S hS hP hft b hbE hτ (z j)).1 (hi ▸ hwqf i)).2
  · obtain ⟨v, hv⟩ := hbhit j
    exact ⟨pointsEquivScheme B S hS Z v, by rwa [Equiv.symm_apply_apply]⟩

/-! ### The decomposition of the chart -/

/-- In the situation of `exists_affine_chart_isolated_fibre_points` there is an elementary étale
neighborhood `U` of `u` such that `Z ×_{Y₀} U` is a sum of schemes `Q a`.  For each point `zᵢ` of
`Z` over the `wⱼ` one of them is finite over `U` and has exactly one point over the distinguished
point of `U`, which lies over `zᵢ`.  One more has no point over the distinguished point of `U` that
lies over a `zᵢ`. -/
theorem exists_etaleNeighbourhood_decomposition_of_isQuasiFiniteAt
    {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hP : IsAlgebraicSpace B S hS P)
    {Y₀ : BigFppfOver B S hS} (hY₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj Y₀))
    (k₁ : P ⟶ yoneda.obj Y₀) (hsep : IsSeparated B S hS k₁)
    (hft : IsLocallyOfFiniteType B S hS k₁)
    (u : points B S hS (yoneda.obj Y₀))
    {p : ℕ} (w : Fin p → points B S hS P)
    (hwu : ∀ j, pointsMap B S hS P k₁ (w j) = u)
    (hwqf : ∀ j, IsQuasiFiniteAt B S hS k₁ (w j)) :
    ∃ (Z : BigFppfOver B S hS) (b : yoneda.obj Z ⟶ P) (τ : Z ⟶ Y₀) (m : ℕ)
      (z : Fin m → (BigFppfOver.toScheme B S hS).obj Z)
      (U : AlgebraicGeometry.EtaleNeighborhood ((BigFppfOver.toScheme B S hS).obj Y₀)
        (pointsToScheme B S hS Y₀ u)) (_ : U.IsElementary)
      (Q : Option (Fin m) → Scheme.{u})
      (ι : ∀ a, Q a ⟶ pullback ((BigFppfOver.toScheme B S hS).map τ) U.toBase)
      (_ : ∀ a, AlgebraicGeometry.IsOpenImmersion (ι a))
      (_ : ∀ a, AlgebraicGeometry.IsClosedImmersion (ι a))
      (_ : IsIso (Sigma.desc ι))
      (v : ∀ i, Q (some i))
      (_ : ∀ i, AlgebraicGeometry.IsFinite
        (ι (some i) ≫ pullback.snd ((BigFppfOver.toScheme B S hS).map τ) U.toBase)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Z) ∧
      IsEtale B S hS b ∧
      yoneda.map τ = b ≫ k₁ ∧
      (∀ i, (ι (some i) ≫
        pullback.fst ((BigFppfOver.toScheme B S hS).map τ) U.toBase) (v i) = z i) ∧
      (∀ i, {q : Q (some i) | (ι (some i) ≫
        pullback.snd ((BigFppfOver.toScheme B S hS).map τ) U.toBase) q = U.point} = {v i}) ∧
      (∀ q : Q none, (ι none ≫
          pullback.snd ((BigFppfOver.toScheme B S hS).map τ) U.toBase) q = U.point →
        ∀ i, (ι none ≫
          pullback.fst ((BigFppfOver.toScheme B S hS).map τ) U.toBase) q ≠ z i) ∧
      (∀ a : (BigFppfOver.toScheme B S hS).obj Z, a ∈ Set.range z ↔
        pointsMap B S hS (yoneda.obj Z) b ((pointsEquivScheme B S hS Z).symm a)
          ∈ Set.range w) ∧
      (∀ j, ∃ a : (BigFppfOver.toScheme B S hS).obj Z,
        pointsMap B S hS (yoneda.obj Z) b
          ((pointsEquivScheme B S hS Z).symm a) = w j) := by
  obtain ⟨Z, b, τ, m, z, hZaff, hbE, hτ, hτft, hzinj, hzs, hziso, hzrange, hhit⟩ :=
    exists_affine_chart_isolated_fibre_points B S hS hP hY₀ k₁ hsep hft u w hwu hwqf
  obtain ⟨U, hUel, Q, ι, hιo, hιc, hιiso, v, hιfin, hv, hfib, -, hnone⟩ :=
    AlgebraicGeometry.exists_elementaryEtaleNeighborhood_decomposition
      ((BigFppfOver.toScheme B S hS).map τ) (pointsToScheme B S hS Y₀ u) m z hzs hzinj hziso
  exact ⟨Z, b, τ, m, z, U, hUel, Q, ι, hιo, hιc, hιiso, v, hιfin, hZaff, hbE, hτ, hv, hfib,
    hnone, hzrange, hhit⟩

/-! ### Affine étale neighborhoods in the site -/

/-- A scheme that lies in the site, with a morphism to an object of the site over `S`, is an
object of the site over `S`. -/
theorem exists_siteObject_toScheme_map_eq {Y₀ : BigFppfOver B S hS} {V : Scheme.{u}}
    (hV : B.Contains V) (ν : V ⟶ (BigFppfOver.toScheme B S hS).obj Y₀) :
    ∃ (Zu : BigFppfOver B S hS) (ν' : Zu ⟶ Y₀)
      (e : (BigFppfOver.toScheme B S hS).obj Zu ≅ V),
      (BigFppfOver.toScheme B S hS).map ν' = e.hom ≫ ν := by
  let Vleft : B.Schemes := B.obj hV
  let ν₀ : Vleft ⟶ Y₀.left := B.inclusion.preimage ν
  refine ⟨Over.mk (ν₀ ≫ Y₀.hom), Over.homMk ν₀, Iso.refl _, ?_⟩
  rw [Iso.refl_hom, Category.id_comp]
  exact B.inclusion.map_preimage (X := Vleft) (Y := Y₀.left) ν

/-- Let `Y₀` be an affine scheme in the site.  Every étale neighborhood of a point of `Y₀` contains
an affine open neighborhood of its distinguished point that lies in the site. -/
theorem exists_affine_siteObject_of_etaleNeighborhood
    {Y₀ : BigFppfOver B S hS} (hY₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj Y₀))
    {s : (BigFppfOver.toScheme B S hS).obj Y₀}
    (U : AlgebraicGeometry.EtaleNeighborhood
      ((BigFppfOver.toScheme B S hS).obj Y₀) s) :
    ∃ (Zu : BigFppfOver B S hS) (ν : Zu ⟶ Y₀)
      (κ : (BigFppfOver.toScheme B S hS).obj Zu ⟶ U.scheme)
      (u' : (BigFppfOver.toScheme B S hS).obj Zu),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Zu) ∧
      AlgebraicGeometry.IsOpenImmersion κ ∧
      κ ≫ U.toBase = (BigFppfOver.toScheme B S hS).map ν ∧
      AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map ν) ∧
      κ u' = U.point ∧
      (BigFppfOver.toScheme B S hS).map ν u' = s := by
  obtain ⟨W, hmem⟩ : ∃ W : U.scheme.affineOpens, U.point ∈ W.1 := by
    obtain ⟨-, ⟨V, hV, rfl⟩, hmemV, -⟩ := U.scheme.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ U.point) isOpen_univ
    exact ⟨⟨V, hV⟩, hmemV⟩
  have hWaff : IsAffine (W.1 : Scheme.{u}) := W.2
  have _ : AlgebraicGeometry.LocallyOfFiniteType (W.1.ι ≫ U.toBase) := inferInstance
  have _ : AlgebraicGeometry.QuasiCompact (W.1.ι ≫ U.toBase) :=
    quasiCompact_of_compactSpace_of_isAffine _ hY₀ inferInstance
  obtain ⟨Zu, ν, e, hν⟩ := exists_siteObject_toScheme_map_eq B S hS
    (contains_of_locallyOfFiniteType_of_quasiCompact B S hS (W.1.ι ≫ U.toBase))
    (W.1.ι ≫ U.toBase)
  have key : ∀ {T : Scheme.{u}} (f : (W.1 : Scheme.{u}) ⟶ T) (x : (W.1 : Scheme.{u})),
      (e.hom ≫ f) (e.inv x) = f x := fun f x ↦ by
    simp
  refine ⟨Zu, ν, e.hom ≫ W.1.ι, e.inv ⟨U.point, hmem⟩, IsAffine.of_isIso e.hom, inferInstance,
    by rw [Category.assoc, hν], by rw [hν]; infer_instance, ?_, ?_⟩
  · exact key W.1.ι _
  · rw [hν]
    exact (key (W.1.ι ≫ U.toBase) _).trans
      ((Scheme.Hom.comp_apply W.1.ι U.toBase ⟨U.point, hmem⟩).trans U.map_point)

end AlgebraicGeometry.Space

end
