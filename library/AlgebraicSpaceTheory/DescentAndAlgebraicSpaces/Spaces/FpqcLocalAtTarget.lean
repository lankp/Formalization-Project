/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductCountable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductPullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineBaseChangeLocal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae

/-!
# A criterion for a property of morphisms to be fpqc local on the base

A property of morphisms of algebraic spaces over `S` that is stable under finite disjoint unions,
can be tested on affine schemes over the target, and descends along faithfully flat morphisms of
affine schemes is fpqc local on the base.

## Main results

* `AlgebraicGeometry.Space.isLocalAtTarget_fpqc_of_affineDescent`: this criterion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Coproduct

variable {I : Type u} {X : I → BigFppfOver B S hS} {V : BigFppfOver B S hS}
  {c : ∀ i, X i ⟶ V}

/-- An object of the big fppf site of `S` whose scheme is empty is initial. -/
private theorem nonempty_isInitial_of_isEmpty (Z : BigFppfOver B S hS)
    (hZ : IsEmpty ((BigFppfOver.toScheme B S hS).obj Z)) : Nonempty (IsInitial Z) :=
  ⟨Over.isInitialOfIsInitialLeft (BigFppfSite.isInitialOfInclusion B
    (isInitialOfIsEmpty (X := (BigFppfOver.toScheme B S hS).obj Z)))⟩

/-- An object of the site that is the disjoint union of a family of objects is their disjoint union
as a sheaf. -/
private theorem nonempty_isColimit_schemeSpace
    (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (X i)) ≅ (BigFppfOver.toScheme B S hS).obj V)
    (he : ∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (X i)) i ≫ e.hom =
      (BigFppfOver.toScheme B S hS).map (c i)) :
    Nonempty (IsColimit (Cofan.mk ((algebraicSpacesToSheaf B S hS).obj (schemeSpace V))
      fun i ↦ (algebraicSpacesToSheaf B S hS).map (schemeSpaceMap (c i)))) := by
  obtain ⟨ho, hcov, hd⟩ := isOpenImmersion_cover_disjoint_of_iso_sigma e he
  have := BigFppfOver.subcanonical_topology B S hS
  have (i : I) : Mono ((Cofan.mk V c).inj i) :=
    have := ho i
    (BigFppfOver.toScheme B S hS).mono_of_mono_map
      (IsOpenImmersion.mono ((BigFppfOver.toScheme B S hS).map (c i)))
  refine ⟨(BigFppfOver.topology B S hS).isColimitCofanMkYoneda X (c := Cofan.mk V c)
    (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS c ho hcov)
    (fun Z hZ ↦ BigFppfOver.bot_mem_topology_of_isInitial B S hS Z hZ)
    fun {i j} hij Z a b hab ↦ nonempty_isInitial_of_isEmpty Z ⟨fun x ↦ ?_⟩⟩
  have hx := congrArg (fun g ↦ (BigFppfOver.toScheme B S hS).map g x) hab
  simp only [Functor.map_comp, Scheme.Hom.comp_apply] at hx
  exact Set.disjoint_left.1 (hd hij) ⟨_, rfl⟩ ⟨_, hx.symm⟩

/-- Let `V` be the disjoint union of finitely many `X i` in the site. An algebraic space over `V` is
the disjoint union of its base changes to the `X i`. -/
private theorem nonempty_isColimit_pullback_fst [Finite I]
    (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (X i)) ≅ (BigFppfOver.toScheme B S hS).obj V)
    (he : ∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (X i)) i ≫ e.hom =
      (BigFppfOver.toScheme B S hS).map (c i)) {W : AlgebraicSpaces B S hS}
    (p : W ⟶ schemeSpace V) :
    Nonempty (IsColimit (Cofan.mk W fun i ↦ pullback.fst p (schemeSpaceMap (c i)))) := by
  obtain ⟨hc⟩ := nonempty_isColimit_schemeSpace e he
  obtain ⟨h⟩ := Sheaf.nonempty_isColimit_cofanMk_of_isPullback _ _ hc
    ((algebraicSpacesToSheaf B S hS).map p) _ _ fun i ↦
      (IsPullback.of_hasPullback p (schemeSpaceMap (c i))).map (algebraicSpacesToSheaf B S hS)
  exact ⟨isColimitOfReflects (algebraicSpacesToSheaf B S hS)
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm h)⟩

end Coproduct

section Criterion

variable {P : MorphismProperty (AlgebraicSpaces B S hS)}

/-- A property that is stable under finite disjoint unions respects isomorphisms. -/
private theorem respectsIso_of_coprod
    (hcoprod : ∀ (n : ℕ)
      (X Y : Fin n → AlgebraicSpaces B S hS)
      (f : ∀ i, X i ⟶ Y i)
      (X₀ Y₀ : AlgebraicSpaces B S hS)
      (ιX : ∀ i, X i ⟶ X₀) (ιY : ∀ i, Y i ⟶ Y₀)
      (g : X₀ ⟶ Y₀),
      IsColimit (Cofan.mk X₀ ιX) → IsColimit (Cofan.mk Y₀ ιY) →
      (∀ i, f i ≫ ιY i = ιX i ≫ g) → (∀ i, P (f i)) → P g) :
    P.RespectsIso :=
  .mk _
    (fun {X Y Z} e f hf ↦ hcoprod 1 (fun _ ↦ Y) (fun _ ↦ Z) (fun _ ↦ f) X Z (fun _ ↦ e.inv)
      (fun _ ↦ 𝟙 Z) (e.hom ≫ f) (Cofan.isColimitMkOfUnique e (Fin 1))
      (Cofan.isColimitMkOfUnique (Iso.refl Z) (Fin 1)) (fun _ ↦ by simp) fun _ ↦ hf)
    (fun {X Y Z} e f hf ↦ hcoprod 1 (fun _ ↦ X) (fun _ ↦ Y) (fun _ ↦ f) X Z (fun _ ↦ 𝟙 X)
      (fun _ ↦ e.hom) (f ≫ e.hom) (Cofan.isColimitMkOfUnique (Iso.refl X) (Fin 1))
      (Cofan.isColimitMkOfUnique e.symm (Fin 1)) (fun _ ↦ by simp) fun _ ↦ hf)

/-- The base change along a composite is the iterated base change. -/
private theorem pullback_snd_snd_iff_of_comp_eq [P.RespectsIso]
    {X Y U W : AlgebraicSpaces B S hS} (f : X ⟶ Y) (u : U ⟶ Y) (h : W ⟶ U) {c : W ⟶ Y}
    (hc : h ≫ u = c) : P (pullback.snd (pullback.snd f u) h) ↔ P (pullback.snd f c) := by
  subst hc
  have he : (pullbackLeftPullbackSndIso f u h).hom ≫ pullback.snd f (h ≫ u) =
      pullback.snd (pullback.snd f u) h := by simp
  rw [← he]
  exact P.cancel_left_of_respectsIso _ _

/-- A property that can be tested on affine schemes over the target is stable under base change. -/
private theorem pullback_mem_of_affine_tests [P.RespectsIso]
    (haffine : ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y),
      P f ↔ ∀ (T : BigAffineFppf B S hS)
        (g : schemeSpace ((BigAffineFppf.inclusion B S hS).obj T) ⟶ Y), P (pullback.snd f g))
    {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Z ⟶ Y)
    (hf : P f) : P (pullback.snd f g) :=
  (haffine _).2 fun T h ↦
    (pullback_snd_snd_iff_of_comp_eq f g h rfl).2 ((haffine f).1 hf T (h ≫ g))

/-- Let `V` be the disjoint union of finitely many `X i` in the site. A morphism to `V` has a
property that is stable under finite disjoint unions if its base changes to the `X i` have it. -/
private theorem of_forall_pullback_snd {I : Type u} [Finite I] {X : I → BigFppfOver B S hS}
    {V : BigFppfOver B S hS} {c : ∀ i, X i ⟶ V}
    (hcoprod : ∀ (n : ℕ)
      (X Y : Fin n → AlgebraicSpaces B S hS)
      (f : ∀ i, X i ⟶ Y i)
      (X₀ Y₀ : AlgebraicSpaces B S hS)
      (ιX : ∀ i, X i ⟶ X₀) (ιY : ∀ i, Y i ⟶ Y₀)
      (g : X₀ ⟶ Y₀),
      IsColimit (Cofan.mk X₀ ιX) → IsColimit (Cofan.mk Y₀ ιY) →
      (∀ i, f i ≫ ιY i = ιX i ≫ g) → (∀ i, P (f i)) → P g)
    (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (X i)) ≅ (BigFppfOver.toScheme B S hS).obj V)
    (he : ∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (X i)) i ≫ e.hom =
      (BigFppfOver.toScheme B S hS).map (c i)) {W : AlgebraicSpaces B S hS}
    (p : W ⟶ schemeSpace V) (h : ∀ i, P (pullback.snd p (schemeSpaceMap (c i)))) : P p := by
  obtain ⟨hV⟩ := nonempty_isColimit_schemeSpace e he
  obtain ⟨hW⟩ := nonempty_isColimit_pullback_fst e he p
  have hV' : IsColimit (Cofan.mk (schemeSpace V) fun i ↦ schemeSpaceMap (c i)) :=
    isColimitOfReflects (algebraicSpacesToSheaf B S hS)
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm hV)
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin I
  exact hcoprod n _ _ (fun i ↦ pullback.snd p (schemeSpaceMap (c (ε.symm i)))) W _ _ _ p
    (Cofan.isColimitEquivOfEquiv (ε := ε.symm) _ hW)
    (Cofan.isColimitEquivOfEquiv (ε := ε.symm) _ hV')
    (fun _ ↦ pullback.condition.symm) fun i ↦ h (ε.symm i)

/-- A morphism out of a disjoint union of schemes is flat and surjective if its components are flat
and jointly surjective. -/
private theorem flat_and_surjective_of_iso_comp_eq_sigmaDesc {J : Type u} {W : J → Scheme.{u}}
    {V T : Scheme.{u}} (e : (∐ W) ≅ V) (g : V ⟶ T) (f : ∀ j, W j ⟶ T)
    (h : e.hom ≫ g = Sigma.desc f) (hf : ∀ j, Flat (f j)) (hs : ∀ x, ∃ j, x ∈ Set.range (f j)) :
    Flat g ∧ Surjective g := by
  have : MorphismProperty.RespectsIso (@Flat.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact ⟨(MorphismProperty.cancel_left_of_respectsIso @Flat e.hom g).1 (h ▸ inferInstance),
    (MorphismProperty.cancel_left_of_respectsIso @Surjective e.hom g).1
      (h ▸ Surjective.sigmaDesc_of_union_range_eq_univ (Set.iUnion_eq_univ_iff.2 hs))⟩

/-- Finitely many morphisms of affine schemes that form an fpqc covering of `T` factor through a
faithfully flat morphism `V ⟶ T`, where `V` is the disjoint union of their sources. -/
private theorem exists_affine_coproduct {T : BigAffineFppf B S hS}
    (U : PreZeroHypercover.{u + 1} T) [Finite U.I₀]
    (hU : Presieve.map (BigAffineFppf.toScheme B S hS) U.presieve₀ ∈
      Scheme.fpqcPrecoverage ((BigAffineFppf.toScheme B S hS).obj T)) :
    ∃ (V : BigAffineFppf B S hS) (g : V ⟶ T)
      (c : ∀ j : Shrink.{u} U.I₀, U.X ((equivShrink.{u} U.I₀).symm j) ⟶ V)
      (e : (∐ fun j : Shrink.{u} U.I₀ ↦
          (BigAffineFppf.toScheme B S hS).obj (U.X ((equivShrink.{u} U.I₀).symm j))) ≅
        (BigAffineFppf.toScheme B S hS).obj V),
      Flat ((BigAffineFppf.toScheme B S hS).map g) ∧
      Surjective ((BigAffineFppf.toScheme B S hS).map g) ∧
      (∀ j : Shrink.{u} U.I₀, c j ≫ g = U.f ((equivShrink.{u} U.I₀).symm j)) ∧
      ∀ j : Shrink.{u} U.I₀, Sigma.ι (fun j : Shrink.{u} U.I₀ ↦ (BigAffineFppf.toScheme B S hS).obj
          (U.X ((equivShrink.{u} U.I₀).symm j))) j ≫ e.hom =
        (BigAffineFppf.toScheme B S hS).map (c j) := by
  have : Finite (Shrink.{u} U.I₀) := Finite.of_equiv U.I₀ (equivShrink.{u} U.I₀)
  have : Countable (Shrink.{u} U.I₀) := Finite.to_countable
  obtain ⟨V, c, e, he, hdesc⟩ := BigFppfOver.exists_coproduct_of_mk_le_aleph0
    (σ := Shrink.{u} U.I₀) Cardinal.mk_le_aleph0
    fun j ↦ (BigAffineFppf.inclusion B S hS).obj (U.X ((equivShrink.{u} U.I₀).symm j))
  obtain ⟨g, hg⟩ := hdesc fun j ↦
    (BigAffineFppf.inclusion B S hS).map (U.f ((equivShrink.{u} U.I₀).symm j))
  have (j : Shrink.{u} U.I₀) : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((BigAffineFppf.inclusion B S hS).obj (U.X ((equivShrink.{u} U.I₀).symm j)))) :=
    (U.X ((equivShrink.{u} U.I₀).symm j)).property
  have hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V) := IsAffine.of_isIso e.inv
  have key : e.hom ≫ (BigFppfOver.toScheme B S hS).map g =
      Sigma.desc fun j ↦
        (BigAffineFppf.toScheme B S hS).map (U.f ((equivShrink.{u} U.I₀).symm j)) :=
    Sigma.hom_ext _ _ fun j ↦ by
      rw [← Category.assoc, he j, ← Functor.map_comp, hg j]
      exact (Sigma.ι_comp_desc (fun j : Shrink.{u} U.I₀ ↦
        (BigAffineFppf.toScheme B S hS).map (U.f ((equivShrink.{u} U.I₀).symm j))) j).symm
  have hU' : (U.map (BigAffineFppf.toScheme B S hS)).presieve₀ ∈ Scheme.precoverage @Flat
      ((BigAffineFppf.toScheme B S hS).obj T) := by
    simpa only [PreZeroHypercover.presieve₀_map] using hU.2
  obtain ⟨hs, hf⟩ := (Scheme.presieve₀_mem_precoverage_iff _).1 hU'
  obtain ⟨hflat, hsurj⟩ := flat_and_surjective_of_iso_comp_eq_sigmaDesc e _ _ key (fun j ↦ hf _)
    fun x ↦ (hs x).imp' (equivShrink.{u} U.I₀) fun j hj ↦ by rwa [Equiv.symm_apply_apply]
  exact ⟨⟨V, hV⟩, ObjectProperty.homMk g, fun j ↦ ObjectProperty.homMk (c j), e, hflat, hsurj,
    fun j ↦ ObjectProperty.hom_ext _ (hg j), he⟩

end Criterion

/-- **Stacks 041J.** Let `P` be a property of morphisms of algebraic spaces over `S`. Suppose that
a morphism between finite disjoint unions has `P` if its components have it, that `f : X ⟶ Y` has
`P` if and only if its base changes to the affine schemes over `Y` have it, and that `P` descends
along surjective flat morphisms of affine schemes. Then `P` is local on the base for the fpqc
topology. -/
@[stacks 041J]
theorem isLocalAtTarget_fpqc_of_affineDescent
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty (AlgebraicSpaces B S hS))
    (hcoprod : ∀ (n : ℕ)
      (X Y : Fin n → AlgebraicSpaces B S hS)
      (f : ∀ i, X i ⟶ Y i)
      (X₀ Y₀ : AlgebraicSpaces B S hS)
      (ιX : ∀ i, X i ⟶ X₀) (ιY : ∀ i, Y i ⟶ Y₀)
      (g : X₀ ⟶ Y₀),
      IsColimit (Cofan.mk X₀ ιX) →
      IsColimit (Cofan.mk Y₀ ιY) →
      (∀ i, f i ≫ ιY i = ιX i ≫ g) →
      (∀ i, P (f i)) → P g)
    (haffine : ∀ {X Y : AlgebraicSpaces B S hS}
      (f : X ⟶ Y),
      P f ↔ ∀ (T : BigAffineFppf B S hS)
        (g : schemeSpace
          ((BigAffineFppf.inclusion B S hS).obj T) ⟶ Y),
        P (pullback.snd f g))
    (hdescent : ∀ (T T' : BigAffineFppf B S hS)
      (g : T' ⟶ T),
      Flat ((BigAffineFppf.toScheme B S hS).map g) →
      Surjective ((BigAffineFppf.toScheme B S hS).map g) →
      ∀ (X : AlgebraicSpaces B S hS)
        (f : X ⟶ schemeSpace
          ((BigAffineFppf.inclusion B S hS).obj T)),
        P (pullback.snd f
          (schemeSpaceMap
            ((BigAffineFppf.inclusion B S hS).map g))) → P f) :
    P.IsLocalAtTarget (Space.Topology.precoverage.{u, v}
      .fpqc B S hS) := by
  have : P.RespectsIso := respectsIso_of_coprod hcoprod
  refine MorphismProperty.IsLocalAtTarget.mk_of_iff (P := P)
    (K := Topology.precoverage.{u, v} .fpqc B S hS) ?_
  rintro X Y f _ ⟨I, Yi, gi, rfl, -, -, hfpqc⟩
  refine ⟨fun hf _ g _ _ ↦ pullback_mem_of_affine_tests haffine f g hf, fun hlocal ↦ ?_⟩
  refine (haffine f).2 fun T h ↦ ?_
  obtain ⟨U, _, hU, hfactor⟩ := hfpqc.2 T h.hom
  obtain ⟨V, g, c, e, hgf, hgs, hcg, he⟩ := exists_affine_coproduct U hU
  have : Finite (Shrink.{u} U.I₀) := Finite.of_equiv U.I₀ (equivShrink.{u} U.I₀)
  refine hdescent T V g hgf hgs _ _ (of_forall_pullback_snd
    (c := fun j ↦ (BigAffineFppf.inclusion B S hS).map (c j)) hcoprod e he _ fun j ↦ ?_)
  obtain ⟨i, a, ha⟩ := hfactor ((equivShrink.{u} U.I₀).symm j)
  refine ((pullback_snd_snd_iff_of_comp_eq (P := P) (pullback.snd f h) _ _ rfl).trans <|
    (pullback_snd_snd_iff_of_comp_eq f h _ rfl).trans
      (pullback_snd_snd_iff_of_comp_eq f (gi i) (ObjectProperty.homMk a)
        (ObjectProperty.hom_ext _ ?_)).symm).2 ?_
  · refine ha.trans ?_
    rw [← hcg j]
    change _ = (yoneda.map _ ≫ yoneda.map _) ≫ h.hom
    rw [← Functor.map_comp, ← Functor.map_comp]
  · exact pullback_mem_of_affine_tests haffine _ _ (hlocal (gi i) (.mk i))

end AlgebraicGeometry.Space

end
