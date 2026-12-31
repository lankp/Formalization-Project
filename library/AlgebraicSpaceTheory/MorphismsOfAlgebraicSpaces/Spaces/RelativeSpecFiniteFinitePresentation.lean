/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeSpecFiniteFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.FiniteDescentFromAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleImageFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecConstruction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeOnSiteAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeSpecPointsSheaf
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SetTheory.FlatSurjective
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The relative spectrum of a finite algebra of finite presentation

Let `X` be an algebraic space over a scheme `S` of a big fppf site and `𝒜` a quasi-coherent sheaf
of `𝒪_X`-algebras which is finite and of finite presentation, in the chartwise sense of
`AlgebraicGeometry.Space.AlgebraSheaf.IsFinite` and
`AlgebraicGeometry.Space.AlgebraSheaf.IsFinitePresentation`.  This file shows that the
relative spectrum `\underline{Spec}_X(𝒜)`, in the form of its functor of points
`AlgebraicGeometry.Space.relativeSpecPoints 𝒜`, is an algebraic space whose projection to `X` is
finite and of finite presentation.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.sectionsBelowCutoff_of_isFinite`: a finite sheaf of
  `𝒪_X`-algebras has fewer than `B.cutoff` sections over every étale chart, which is the size
  condition under which the relative spectrum is constructed.
* `AlgebraicGeometry.Space.presheaf_relativeSpecPointsπ_of_affineChart`: a property of morphisms of
  schemes which is stable under base change, Zariski local and fppf local on the target, and holds
  for `Spec 𝒜(V) ⟶ V` at every affine étale chart `V`, holds for every represented base change of
  the projection of the relative spectrum.
* `AlgebraicGeometry.Space.isAlgebraicSpace_isFinite_isFinitePresentation_relativeSpecPointsπ`:
  the main statement.

## Implementation notes

**The size bound.**  Over an affine chart `W` the ring `𝒜(W)` is a finite module over `Γ(W)`, hence
has at most `max ℵ₀ #Γ(W)` elements.  Over an arbitrary chart `V` the sections inject into the
product of those over the affine opens; with `s` the size of `V` each factor has at most `2 ^ s`
elements and there are at most `s` factors, so `#𝒜(V) ≤ (2 ^ s) ^ s = 2 ^ s`, which is below the
cutoff, a strong limit.

**Finiteness and finite presentation.**  Over the affine opens `V` of an étale atlas `U ⟶ X` the
fibre of the projection is `Spec 𝒜(V) ⟶ V`.  These glue over `U`, the properties being Zariski
local on the target, and the properties descend along the atlas, being fppf local on the target.

## References

* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 0GUM](https://stacks.math.columbia.edu/tag/0GUM)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03XP](https://stacks.math.columbia.edu/tag/03XP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The size bound for a finite algebra -/

/-- A finite ring map does not raise the cardinality beyond `max ℵ₀`: the target is a quotient of
a finite power of the source. -/
theorem _root_.RingHom.Finite.mk_le {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.Finite) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hR : #R ≤ κ) : #A ≤ κ := by
  let := f.toAlgebra
  have : Module.Finite R A := hf
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R A
  calc #A ≤ #(Fin n → R) := mk_le_of_surjective hg
    _ = #R ^ n := by simp
    _ ≤ κ ^ n := power_le_power_right hR
    _ ≤ κ := power_nat_le hκ

/-- The sections of a sheaf of algebras over a chart inject into the product of its sections over
the affine opens of the chart. -/
private theorem injective_pi_map_openChartInclusion {X : AlgebraicSpaces B S hS}
    (A : AlgebraSheaf.{u, u} B S hS X.1 X.2) (V : SmallEtale B S hS X.1) :
    Function.Injective fun (a : A.right.obj.obj (op V)) (O : (chartScheme V).affineOpens) ↦
      (A.right.obj ⋙ CategoryTheory.forget CommRingCat.{u}).map
        (openChartInclusion B S hS X.1 V O.1).op a := by
  have h : Presieve.IsSheaf (SmallEtale.topology B S hS X.1)
      (A.right.obj ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf _ A.right.property)
  intro a b hab
  refine (h _ (SmallEtale.ofArrows_openChart_affineOpens_mem B S hS X.1 V)).isSeparatedFor.ext ?_
  rintro Z f ⟨_, h, _, ⟨O⟩, rfl⟩
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg _ (congrFun hab O.down)

variable {B S hS} in
/-- **A finite sheaf of `𝒪_X`-algebras has fewer than `B.cutoff` sections over every étale
chart.** -/
theorem AlgebraSheaf.sectionsBelowCutoff_of_isFinite {X : AlgebraicSpaces B S hS}
    {A : AlgebraSheaf.{u, u} B S hS X.1 X.2} (hAfin : A.IsFinite) :
    AlgebraSheaf.SectionsBelowCutoff B S hS A := by
  intro V
  set s := (chartScheme V).size
  have hs0 : ℵ₀ ≤ s := Scheme.aleph0_le_size _
  have hscut : s < B.cutoff := V.obj.left.left.property
  have hO : ∀ O : (chartScheme V).affineOpens,
      #(A.right.obj.obj (op (openChart B S hS X.1 V O.1))) ≤ 2 ^ s := fun O ↦
    RingHom.Finite.mk_le (hAfin _ (isAffine_chartScheme_openChart B S hS X.1 V O))
      (hs0.trans (cantor s).le)
      ((Scheme.mk_sections_le_two_pow_size _ ⊤).trans
        (power_le_power_left two_ne_zero (Scheme.size_coe_opens_le (chartScheme V) O.1)))
  calc #(A.right.obj.obj (op V))
      ≤ #(∀ O : (chartScheme V).affineOpens,
          A.right.obj.obj (op (openChart B S hS X.1 V O.1))) :=
        mk_le_of_injective (injective_pi_map_openChartInclusion B S hS A V)
    _ = Cardinal.prod fun O : (chartScheme V).affineOpens ↦
          #(A.right.obj.obj (op (openChart B S hS X.1 V O.1))) := mk_pi _
    _ ≤ Cardinal.prod fun _ : (chartScheme V).affineOpens ↦ (2 ^ s : Cardinal.{u}) :=
          prod_le_prod _ _ hO
    _ = (2 ^ s) ^ #(chartScheme V).affineOpens := prod_const' _ _
    _ ≤ (2 ^ s) ^ s := power_le_power_left (power_ne_zero _ two_ne_zero)
          (Scheme.mk_affineOpens_le_size _)
    _ = 2 ^ s := by rw [← power_mul, mul_eq_self hs0]
    _ < B.cutoff := B.cutoff_isStrongPrelimit hscut

/-! ### The spectrum over an affine chart -/

section AffineChart

variable {X : AlgebraicSpaces B S hS} (A : AlgebraSheaf.{u, u} B S hS X.1 X.2)
  (V : SmallEtale B S hS X.1) [IsAffine (chartScheme V)]

/-- Over an affine chart of a finite algebra, `Spec 𝒜(V) ⟶ V` is finite. -/
theorem isFinite_specChartMap (hAfin : A.IsFinite) :
    _root_.AlgebraicGeometry.IsFinite (specChartMap B S hS A V) := by
  have : _root_.AlgebraicGeometry.IsFinite (Spec.map (chartAlgebraMap B S hS A V)) :=
    (IsFinite.SpecMap_iff _).2 (hAfin V ‹IsAffine (chartScheme V)›)
  unfold specChartMap
  infer_instance

/-- Over an affine chart of an algebra of finite presentation, `Spec 𝒜(V) ⟶ V` is locally of
finite presentation. -/
theorem locallyOfFinitePresentation_specChartMap (hAfp : A.IsFinitePresentation) :
    LocallyOfFinitePresentation (specChartMap B S hS A V) := by
  have : LocallyOfFinitePresentation (Spec.map (chartAlgebraMap B S hS A V)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (hAfp V ‹IsAffine (chartScheme V)›)
  unfold specChartMap
  infer_instance

end AffineChart

/-! ### Properties of the projection which are local on the target -/

section Projection

variable {X : AlgebraicSpaces B S hS} (A : AlgebraSheaf.{u, u} B S hS X.1 X.2)
  (hA : AlgebraSheaf.SectionsBelowCutoff B S hS A) (hAq : A.IsQuasicoherent)

include hA hAq in
/-- Let `Q` be Zariski local on the target.  If `Spec 𝒜(V) ⟶ V` has `Q` for every affine étale chart
`V` of `X`, then the base change of the projection of the relative spectrum to an étale atlas `U` is
represented by a morphism of schemes with `Q`. -/
private theorem presheaf_pullback_snd_relativeSpecPointsπ (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] (hQ : IsZariskiLocalAtTarget Q)
    (hQV : ∀ (V : SmallEtale B S hS X.1) [IsAffine (chartScheme V)],
      Q (specChartMap B S hS A V)) (U : SmallEtale B S hS X.1) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.snd (relativeSpecPointsπ B S hS A) U.obj.hom) := by
  set π := relativeSpecPointsπ B S hS A
  obtain ⟨V', hV'⟩ := AlgebraSheaf.exists_surjective_map_affineOpens B S hS A U
  choose V u hu hurange hVaff using
    fun O ↦ BigFppfOver.exists_affineOpen_restrict B S hS U.obj.left O
  have hu' : ∀ O, AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (u O)) :=
    hu
  let Vc : ∀ O, SmallEtale B S hS X.1 := fun O ↦
    etaleChartOfIsEtale B S hS (yoneda.map (u O) ≫ U.obj.hom)
      (isEtale_yoneda_map_comp_of_isOpenImmersion B S hS U (u O))
  have hVcaff : ∀ O, IsAffine (chartScheme (Vc O)) := hVaff
  have hpb : ∀ O, IsPullback (affineChartSpecToPoints B S hS A hA (Vc O)
      (exists_chartEval_eq B S hS A hAq (Vc O)))
      (yoneda.map (affineChartSpecHom B S hS A hA (Vc O))) π (yoneda.map (u O) ≫ U.obj.hom) :=
    fun O ↦ isPullback_affineChartSpec B S hS A hA (Vc O)
      (injective_chartEval_of_isAffine B S hS A hAq (Vc O))
      (exists_chartEval_eq B S hS A hAq (Vc O))
  obtain ⟨Y₀, e, P, hP, hQP⟩ := exists_representing_over_of_openCover_of_size_le B S hS hQ
    (BigFppfOver.isSheaf_pullback_yoneda_obj π U.obj.hom (isSheaf_relativeSpecPoints B S hS A)
      X.2.isSheaf) (pullback.snd π U.obj.hom) hu
    (fun y ↦ by
      obtain ⟨O, hO⟩ := TopologicalSpace.Opens.mem_iSup.1
        ((iSup_affineOpens_eq_top _).ge (Set.mem_univ y))
      exact ⟨O, by rwa [hurange O]⟩)
    (fun O ↦ IsPullback.of_right' (hpb O) (IsPullback.of_hasPullback π U.obj.hom))
    (fun O ↦ (toScheme_map_affineChartSpecHom B S hS A hA (Vc O)).symm ▸ hQV (Vc O))
    (max_lt B.aleph0_lt_cutoff (hA V'))
    (fun O ↦ size_spec_sections_le_of_isOpenImmersion B S hS A hV' (u O))
  rw [show pullback.snd π U.obj.hom = e.hom ≫ yoneda.map P by rw [← hP, Iso.hom_inv_id_assoc]]
  exact MorphismProperty.RespectsIso.precomp _ e.hom _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ P).2 hQP)

include hA hAq in
/-- **A property local on the target which holds over every affine chart holds for the projection
of the relative spectrum.**  Let `Q` be a property of morphisms of schemes, stable under base
change, Zariski local on the target and descending along surjective flat morphisms locally of
finite presentation.  If `Spec 𝒜(V) ⟶ V` has `Q` for every affine étale chart `V` of `X`, then
every represented base change of `π : \underline{Spec}_X(𝒜) ⟶ X` has `Q`. -/
theorem presheaf_relativeSpecPointsπ_of_affineChart (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] (hQ : IsZariskiLocalAtTarget Q)
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hQV : ∀ (V : SmallEtale B S hS X.1) [IsAffine (chartScheme V)],
      Q (specChartMap B S hS A V)) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (relativeSpecPointsπ B S hS A) := by
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsAffineHom.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hF := isSheaf_relativeSpecPoints B S hS A
  obtain ⟨-, hπ⟩ :=
    isAlgebraicSpace_and_presheaf_isAffineHom_relativeSpecPoints B S hS A hA hF hAq
  obtain ⟨U, a, hs, he⟩ := X.2.exists_atlas
  have hVP : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf
        (pullback.snd (relativeSpecPointsπ B S hS A) a) :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).of_isPullback
      (IsPullback.of_hasPullback _ a) hπ
  exact presheaf_of_surjectiveEtaleChart_of_descent
    (isEffectiveDescentAlongSurjectiveEtale_isAffineHom B S hS) hF X.2.isSheaf hs he hVP
    (presheaf_pullback_snd_relativeSpecPointsπ B S hS A hA hAq Q hQ hQV
      ⟨CostructuredArrow.mk a, he⟩)

end Projection

/-- A property of morphisms of schemes which holds for affine morphisms holds for every
`IsAffineHom` presheaf morphism. -/
private theorem presheaf_of_isAffineHom {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf f)
    {P : MorphismProperty Scheme.{u}}
    (h : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y) [_root_.AlgebraicGeometry.IsAffineHom g], P g) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f :=
  MorphismProperty.relative_monotone
    (fun _ _ _q (_hq : _root_.AlgebraicGeometry.IsAffineHom _) ↦ h _) _ hf

/-! ### The main statement -/

/-- **The relative spectrum of a finite quasi-coherent algebra of finite presentation is an
algebraic space, finite and of finite presentation over the base.**

Let `X` be an algebraic space over `S` and `𝒜` a quasi-coherent sheaf of `𝒪_X`-algebras whose
structure map is finite and of finite presentation on every affine étale chart. Then the functor of
points of `\underline{Spec}_X(𝒜)` is an algebraic space, and its projection to `X` is finite [Stacks
Project, Tag 03ZP] and of finite presentation [Stacks Project, Tag 03XP]. -/
theorem isAlgebraicSpace_isFinite_isFinitePresentation_relativeSpecPointsπ
    {X : AlgebraicSpaces B S hS} (A : AlgebraSheaf.{u, u} B S hS X.1 X.2)
    (hAq : A.IsQuasicoherent) (hAfin : A.IsFinite) (hAfp : A.IsFinitePresentation) :
    IsAlgebraicSpace B S hS (relativeSpecPoints B S hS A) ∧
      IsFinite B S hS (relativeSpecPointsπ B S hS A) ∧
      IsFinitePresentation B S hS (relativeSpecPointsπ B S hS A) := by
  have hA := AlgebraSheaf.sectionsBelowCutoff_of_isFinite hAfin
  obtain ⟨hP, hπ⟩ := isAlgebraicSpace_and_presheaf_isAffineHom_relativeSpecPoints B S hS A hA
    (isSheaf_relativeSpecPoints B S hS A) hAq
  have := isFinite_descendsAlong_fppf.{u}
  have hfin : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (relativeSpecPointsπ B S hS A) :=
    presheaf_relativeSpecPointsπ_of_affineChart B S hS A hA hAq _ isZariskiLocalAtTarget_isFinite
      fun V _ ↦ isFinite_specChartMap B S hS A V hAfin
  have hlfploc : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FinitePresentation)
  have := descendsAlong_fppf_of_descendsAlong_fpqc (@LocallyOfFinitePresentation.{u})
  have hlfp : (MorphismProperty.inverseImage
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (relativeSpecPointsπ B S hS A) :=
    presheaf_relativeSpecPointsπ_of_affineChart B S hS A hA hAq _ hlfploc
      fun V _ ↦ locallyOfFinitePresentation_specChartMap B S hS A V hAfp
  refine ⟨hP, isFinite_of_presheaf_isFinite _ hfin, ?_, ?_, ?_⟩
  · exact presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS _
      (fun i p hi hp ↦ by
        have : Etale i := hi
        have : LocallyOfFinitePresentation p := hp
        infer_instance) _ hlfp
  · exact isQuasiCompact_of_presheaf B S hS _
      (presheaf_of_isAffineHom B S hS hπ (P := @QuasiCompact) fun _ _ ↦ inferInstance)
  · exact isQuasiSeparated_of_isSeparated B S hS
      ((isSeparated_iff_presheaf B S hS _ hP X.2 hπ.rep).2
        (presheaf_of_isAffineHom B S hS hπ (P := @_root_.AlgebraicGeometry.IsSeparated)
          fun _ _ ↦ inferInstance))

end AlgebraicGeometry.Space

end
