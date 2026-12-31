/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceSquareGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocusRelativeSizeBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteCoproductLargeValued
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquarePushout
import all AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquarePushout
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Glueing closed subspaces along an elementary distinguished square

Let `U₀ ⊆ W` and `f : V ⟶ W` be an elementary distinguished square of algebraic spaces.
Closed subspaces `T₀ ⊆ U₀` and `T₂ ⊆ V` which agree over `U₀ ×[W] V` glue to a closed subspace of
`W`.  It is of finite presentation if `T₀` and `T₂` are.

## Main definitions

* `Space.glueSubfunctor`: the subfunctor of `F` glued from subfunctors of the sources of a family of
  morphisms to `F`.
* `Space.squareGlue`: the case of an elementary distinguished square.

## Main results

* `Space.preimage_ι_squareGlue`, `Space.preimage_squareGlue`: the restrictions to `U₀` and to `V`
  are `T₀` and `T₂`.
* `Space.isClosedSubspace_squareGlue`, `Space.isFinitePresentation_squareGlue`
* `Space.le_of_isFppfCovering`, `Space.le_of_isElementaryDistinguishedSquare`: an inclusion of
  subsheaves is local.

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 041T](https://stacks.math.columbia.edu/tag/041T)
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
* [Stacks Project, Tag 0DVI](https://stacks.math.columbia.edu/tag/0DVI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] AlgebraicGeometry.Space.pointTopology

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An inclusion of subsheaves can be checked on an fppf covering. -/
theorem le_of_isFppfCovering {I : Type v} {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hf : IsFppfCovering B S hS X f) (φ : G ⟶ F)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) {A A' : Subfunctor G}
    (hA' : Presheaf.IsSheaf (BigFppfOver.topology B S hS) A'.toFunctor)
    (h : ∀ (i : I) (W : BigFppfOver B S hS) (y : G.obj (op W)) (η : (X i).obj (op W)),
      y ∈ A.obj (op W) → (f i).app (op W) η = φ.app (op W) y → y ∈ A'.obj (op W)) :
    A ≤ A' := by
  intro U x hx
  obtain ⟨R, hR, hfac⟩ := exists_sieve_factorization_of_isFppfCovering B S hS X f hf U.unop
    (yonedaEquiv.symm (φ.app U x))
  refine mem_obj_of_sieve_le B S hS hG A' hA' x R hR fun {V} m hm ↦ ?_
  obtain ⟨i, η, hη⟩ := hfac m hm
  refine h i V _ (yonedaEquiv η) (A.map m.op hx) ?_
  have h1 := congrArg yonedaEquiv hη
  rw [yonedaEquiv_comp, ← yonedaEquiv_naturality, Equiv.apply_symm_apply] at h1
  rw [h1]
  exact (NatTrans.naturality_apply φ m.op x).symm

/-- The subfunctor of `F` glued from subfunctors `T i` of `X i` along `f i : X i ⟶ F`: the sections
`x` such that every section of `X i` over a restriction of `x` is in `T i`. -/
def glueSubfunctor {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : ∀ i, X i ⟶ F) (T : ∀ i, Subfunctor (X i)) :
    Subfunctor F where
  obj U := {x | ∀ (W : BigFppfOver B S hS) (k : W ⟶ U.unop) (i : I) (η : (X i).obj (op W)),
    (f i).app (op W) η = F.map k.op x → η ∈ (T i).obj (op W)}
  map := by
    intro U U' g x hx W k i η hη
    exact hx W (k ≫ g.unop) i η (by
      rw [hη, op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply])

variable {B S hS}

/-- The preimage of the glued subfunctor in `X i` is contained in `T i`. -/
theorem preimage_glueSubfunctor_le {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : ∀ i, X i ⟶ F) (T : ∀ i, Subfunctor (X i))
    (i : I) : (glueSubfunctor B S hS f T).preimage (f i) ≤ T i := by
  intro U η hη
  exact hη U.unop (𝟙 _) i η (by simp)

/-- If the `T i` agree on overlaps, then the preimage of the glued subfunctor in `X i` is `T i`. -/
theorem preimage_glueSubfunctor_eq {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : ∀ i, X i ⟶ F) (T : ∀ i, Subfunctor (X i))
    (hcompat : ∀ (i j : I) (W : BigFppfOver B S hS) (η : (X i).obj (op W))
      (η' : (X j).obj (op W)), η ∈ (T i).obj (op W) → (f i).app (op W) η = (f j).app (op W) η' →
        η' ∈ (T j).obj (op W))
    (i : I) : (glueSubfunctor B S hS f T).preimage (f i) = T i := by
  refine le_antisymm (preimage_glueSubfunctor_le f T i) fun U η hη W k j η' hη' ↦ ?_
  refine hcompat i j W _ η' ((T i).map k.op hη) ?_
  rw [hη']
  exact NatTrans.naturality_apply (f i) k.op η

/-- The subfunctor glued from subsheaves is a sheaf. -/
theorem isSheaf_glueSubfunctor {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : ∀ i, X i ⟶ F) (T : ∀ i, Subfunctor (X i))
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hX : ∀ i, Presheaf.IsSheaf (BigFppfOver.topology B S hS) (X i))
    (hT : ∀ i, Presheaf.IsSheaf (BigFppfOver.topology B S hS) (T i).toFunctor) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (glueSubfunctor B S hS f T).toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type] at hF ⊢
  refine ((glueSubfunctor B S hS f T).isSheaf_iff hF).2 fun U s hs W k i η hη ↦ ?_
  refine mem_obj_of_sieve_le B S hS (hX i) (T i) (hT i) η _
    ((BigFppfOver.topology B S hS).pullback_stable k hs) fun {V} m hm ↦ ?_
  refine hm V (𝟙 _) i _ ?_
  rw [op_id, Functor.map_id_apply, NatTrans.naturality_apply, hη, op_comp,
    Functor.map_comp_apply]

section Square

variable {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

variable (B S hS) in
/-- The subfunctor of `W` glued from subfunctors of `U₀ ⊆ W` and of `V` along `f : V ⟶ W`. -/
def squareGlue (U₀ : Subfunctor W) (f : V ⟶ W) (T₀ : Subfunctor U₀.toFunctor)
    (T₂ : Subfunctor V) : Subfunctor W :=
  glueSubfunctor B S hS (I := Bool) (X := fun | false => U₀.toFunctor | true => V)
    (fun | false => U₀.ι | true => f) (fun | false => T₀ | true => T₂)

/-- Two sections with the same image give a section of the fibre product. -/
theorem exists_pullback_section {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : X ⟶ Z)
    (b : Y ⟶ Z) {T : BigFppfOver B S hS} (x : X.obj (op T)) (y : Y.obj (op T))
    (h : a.app (op T) x = b.app (op T) y) :
    ∃ z : (pullback a b).obj (op T), (pullback.fst a b).app (op T) z = x ∧
      (pullback.snd a b).app (op T) z = y := by
  have hh : yonedaEquiv.symm x ≫ a = yonedaEquiv.symm y ≫ b := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  refine ⟨yonedaEquiv (pullback.lift _ _ hh), ?_, ?_⟩
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The two preimages of `T₂` in `V ×[W] V` are equal. -/
private theorem preimage_fst_le_preimage_snd (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₂ : IsClosedSubspace B S hS T₂)
    (hcompat : ∀ (Y : BigFppfOver B S hS) (a : U₀.toFunctor.obj (op Y)) (b : V.obj (op Y)),
      U₀.ι.app (op Y) a = f.app (op Y) b → (a ∈ T₀.obj (op Y) ↔ b ∈ T₂.obj (op Y))) :
    T₂.preimage (pullback.fst f f) ≤ T₂.preimage (pullback.snd f f) := by
  have hV := h.isAlgebraicSpace
  have hR := isAlgebraicSpace_pullback B S hS f f hV hV hW
  have hA' := (isClosedSubspace_preimage B S hS (pullback.snd f f) T₂ hV hR hT₂).1.isSheaf
  refine le_of_isFppfCovering B S hS (isFppfCovering_overlap B S hS hW U₀ f h)
    (𝟙 _) hR.isSheaf hA' ?_
  rintro (_ | _) Y' y η hy hη
  · change (pullback.diagonal f).app (op Y') η = y at hη
    subst hη
    change (pullback.snd f f).app _ _ ∈ T₂.obj _
    have h1 := congrArg (fun m ↦ m.app (op Y') η) (pullback.diagonal_fst f)
    have h2 := congrArg (fun m ↦ m.app (op Y') η) (pullback.diagonal_snd f)
    simp only [NatTrans.comp_app_apply, NatTrans.id_app, types_id_apply] at h1 h2
    change (pullback.fst f f).app _ _ ∈ T₂.obj _ at hy
    rw [h2]
    rwa [h1] at hy
  · change (pullback.snd U₀.ι (pullback.fst f f ≫ f)).app (op Y') η = y at hη
    subst hη
    change (pullback.fst f f).app _ _ ∈ T₂.obj _ at hy
    change (pullback.snd f f).app _ _ ∈ T₂.obj _
    have hc1 := congrArg (fun m ↦ m.app (op Y') η)
      (pullback.condition (f := U₀.ι) (g := pullback.fst f f ≫ f))
    have hc2 := congrArg (fun m ↦ m.app (op Y')
      ((pullback.snd U₀.ι (pullback.fst f f ≫ f)).app (op Y') η))
      (pullback.condition (f := f) (g := f))
    simp only [NatTrans.comp_app_apply] at hc1 hc2
    have ha := (hcompat Y' _ _ hc1).2 hy
    exact (hcompat Y' _ _ (hc1.trans hc2)).1 ha

/-- If one of two sections of `V` with the same image in `W` is in `T₂`, then so is the other. -/
theorem mem_of_app_eq_of_isElementaryDistinguishedSquare (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₂ : IsClosedSubspace B S hS T₂)
    (hcompat : ∀ (Y : BigFppfOver B S hS) (a : U₀.toFunctor.obj (op Y)) (b : V.obj (op Y)),
      U₀.ι.app (op Y) a = f.app (op Y) b → (a ∈ T₀.obj (op Y) ↔ b ∈ T₂.obj (op Y)))
    {Y : BigFppfOver B S hS} (b b' : V.obj (op Y)) (hbb : f.app (op Y) b = f.app (op Y) b')
    (hb : b ∈ T₂.obj (op Y)) : b' ∈ T₂.obj (op Y) := by
  obtain ⟨z, hz1, hz2⟩ := exists_pullback_section f f b b' hbb
  have hz : (pullback.fst f f).app (op Y) z ∈ T₂.obj (op Y) := by rwa [hz1]
  have := preimage_fst_le_preimage_snd hW h hT₂ hcompat _ hz
  change (pullback.snd f f).app (op Y) z ∈ T₂.obj (op Y) at this
  rwa [hz2] at this

/-- `T₀` and `T₂` agree on all overlaps. -/
theorem squareGlue_compat (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₂ : IsClosedSubspace B S hS T₂)
    (hcompat : ∀ (Y : BigFppfOver B S hS) (a : U₀.toFunctor.obj (op Y)) (b : V.obj (op Y)),
      U₀.ι.app (op Y) a = f.app (op Y) b → (a ∈ T₀.obj (op Y) ↔ b ∈ T₂.obj (op Y))) :
    ∀ (i j : Bool) (Y : BigFppfOver B S hS)
      (η : ((fun | false => U₀.toFunctor | true => V : Bool → _) i).obj (op Y))
      (η' : ((fun | false => U₀.toFunctor | true => V : Bool → _) j).obj (op Y)),
      η ∈ ((fun | false => T₀ | true => T₂ :
        ∀ i, Subfunctor ((fun | false => U₀.toFunctor | true => V : Bool → _) i)) i).obj (op Y) →
      ((fun | false => U₀.ι | true => f :
        ∀ i, (fun | false => U₀.toFunctor | true => V : Bool → _) i ⟶ W) i).app (op Y) η =
      ((fun | false => U₀.ι | true => f :
        ∀ i, (fun | false => U₀.toFunctor | true => V : Bool → _) i ⟶ W) j).app (op Y) η' →
      η' ∈ ((fun | false => T₀ | true => T₂ :
        ∀ i, Subfunctor ((fun | false => U₀.toFunctor | true => V : Bool → _) i)) j).obj
          (op Y) := by
  rintro (_ | _) (_ | _) Y η η' hη he
  · exact Subtype.ext he ▸ hη
  · exact (hcompat Y η η' he).1 hη
  · exact (hcompat Y η' η he.symm).2 hη
  · exact mem_of_app_eq_of_isElementaryDistinguishedSquare hW h hT₂ hcompat η η' he hη

/-- The restriction of the glued subfunctor to `U₀` is `T₀`. -/
theorem preimage_ι_squareGlue (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₂ : IsClosedSubspace B S hS T₂)
    (hcompat : ∀ (Y : BigFppfOver B S hS) (a : U₀.toFunctor.obj (op Y)) (b : V.obj (op Y)),
      U₀.ι.app (op Y) a = f.app (op Y) b → (a ∈ T₀.obj (op Y) ↔ b ∈ T₂.obj (op Y))) :
    (squareGlue B S hS U₀ f T₀ T₂).preimage U₀.ι = T₀ :=
  preimage_glueSubfunctor_eq _ _ (squareGlue_compat hW h hT₂ hcompat) false

/-- The preimage of the glued subfunctor in `V` is `T₂`. -/
theorem preimage_squareGlue (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₂ : IsClosedSubspace B S hS T₂)
    (hcompat : ∀ (Y : BigFppfOver B S hS) (a : U₀.toFunctor.obj (op Y)) (b : V.obj (op Y)),
      U₀.ι.app (op Y) a = f.app (op Y) b → (a ∈ T₀.obj (op Y) ↔ b ∈ T₂.obj (op Y))) :
    (squareGlue B S hS U₀ f T₀ T₂).preimage f = T₂ :=
  preimage_glueSubfunctor_eq _ _ (squareGlue_compat hW h hT₂ hcompat) true

/-- The subfunctor glued from closed subspaces is a sheaf. -/
theorem isSheaf_squareGlue (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₀ : IsClosedSubspace B S hS T₀)
    (hT₂ : IsClosedSubspace B S hS T₂) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (squareGlue B S hS U₀ f T₀ T₂).toFunctor :=
  isSheaf_glueSubfunctor _ _ hW.isSheaf
    (by rintro (_ | _); exacts [h.isOpenSubspace.1.isSheaf, h.isAlgebraicSpace.isSheaf])
    (by rintro (_ | _); exacts [hT₀.1.isSheaf, hT₂.1.isSheaf])

end Square

section Closed

variable {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let the preimage of `T ⊆ W` along `g : Y ⟶ W` be closed.  If `h_A ⟶ h_c ⟶ W` factors through
`g`, then the base change of `T` to `A` is a closed subscheme. -/
private theorem exists_isPullback_of_factor {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (T : Subfunctor W) (g : Y ⟶ W) (hc : IsClosedImmersion B S hS (T.preimage g).ι)
    {A c : BigFppfOver B S hS} (b : yoneda.obj A ⟶ Y) (j : A ⟶ c) (x : yoneda.obj c ⟶ W)
    (hb : b ≫ g = yoneda.map j ≫ x) :
    ∃ (W' : BigFppfOver B S hS) (p : W' ⟶ A) (q' : yoneda.obj W' ⟶ pullback T.ι x),
      IsPullback q' (yoneda.map p) (pullback.snd T.ι x) (yoneda.map j) ∧
        _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map p) := by
  have s := (hc.rep.isPullback b).paste_horiz (Subfunctor.isPullback_preimage g T)
  rw [hb] at s
  exact ⟨_, _, _, IsPullback.of_right' s (IsPullback.of_hasPullback T.ι x), hc.property_snd b⟩

/-- The sizes of finitely many schemes of the site have a bound in the site. -/
private theorem exists_size_le_of_finite {I : Type u} [Finite I] (A : I → BigFppfOver B S hS) :
    ∃ μ < B.cutoff, Cardinal.aleph0 ≤ μ ∧
      ∀ i, ((BigFppfOver.toScheme B S hS).obj (A i)).size ≤ μ := by
  have := Fintype.ofFinite I
  let s (i : I) := ((BigFppfOver.toScheme B S hS).obj (A i)).size
  refine ⟨Finset.univ.sup s ⊔ Cardinal.aleph0,
    max_lt ((Finset.sup_lt_iff ?_).2 fun i _ ↦ (A i).left.property) B.aleph0_lt_cutoff,
    le_sup_right, fun i ↦ (Finset.le_sup (f := s) (Finset.mem_univ i)).trans le_sup_left⟩
  exact Cardinal.aleph0_pos.trans B.aleph0_lt_cutoff

/-- Let `u i : A i ⟶ a` be a finite étale covering such that each `h_(A i) ⟶ h_a ⟶ W` factors
through a morphism to `W` along which the preimage of `T ⊆ W` is closed.  Then the base change of
`T` to `h_a` is closed. -/
private theorem isClosedImmersion_pullback_snd_of_etaleCovering (hW : IsAlgebraicSpace B S hS W)
    {T : Subfunctor W} (hT : Presheaf.IsSheaf (BigFppfOver.topology B S hS) T.toFunctor)
    {I : Type u} [Finite I] {a : BigFppfOver B S hS} (x : yoneda.obj a ⟶ W)
    {A : I → BigFppfOver B S hS} (u : ∀ i, A i ⟶ a)
    (hu : ∀ i, _root_.AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map (u i)))
    (hcov : ∀ y : (BigFppfOver.toScheme B S hS).obj a,
      ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (u i)))
    (hc : ∀ i, ∃ (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : Y ⟶ W) (b : yoneda.obj (A i) ⟶ Y),
      IsClosedImmersion B S hS (T.preimage g).ι ∧ b ≫ g = yoneda.map (u i) ≫ x) :
    IsClosedImmersion B S hS (pullback.snd T.ι x) := by
  obtain ⟨μ, hμ, hμ₀, hA⟩ := exists_size_le_of_finite A
  obtain ⟨c, j, q, hjq, hjopen, hjcov, hqs, hqe, -, -⟩ :=
    BigFppfOver.exists_surjective_etale_sigma_of_etaleCover B S hS A a u hu hcov hμ
      (Cardinal.mk_le_aleph0.trans hμ₀) hA
  have hpiece (i : I) : ∃ (W' : BigFppfOver B S hS) (p : W' ⟶ A i)
      (q' : yoneda.obj W' ⟶ pullback T.ι (yoneda.map q ≫ x)),
      IsPullback q' (yoneda.map p) (pullback.snd T.ι (yoneda.map q ≫ x)) (yoneda.map (j i)) ∧
        _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map p) := by
    obtain ⟨Y, g, b, hg, hb⟩ := hc i
    refine exists_isPullback_of_factor T g hg b (j i) _ ?_
    rw [hb, ← Category.assoc, ← Functor.map_comp, hjq i]
  choose W' p q' hpb hpc using hpiece
  obtain ⟨ν, hν, -, hW'⟩ := exists_size_le_of_finite W'
  obtain ⟨Y, e, P, heP, hPc⟩ := exists_representing_over_of_openCover_of_size_le B S hS
    (Q := @_root_.AlgebraicGeometry.IsClosedImmersion) inferInstance
    (BigFppfOver.isSheaf_pullback_yoneda_obj T.ι _ hT hW.isSheaf)
    (pullback.snd T.ι (yoneda.map q ≫ x)) hjopen hjcov hpb hpc hν hW'
  have hPp : IsClosedImmersion B S hS (yoneda.map P) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ P).2 hPc
  rw [← heP] at hPp
  exact isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion B S hS T.ι hT hW.isSheaf
    x q hqs hqe _ _ (IsPullback.of_hasPullback T.ι (yoneda.map q ≫ x))
    ((MorphismProperty.cancel_left_of_respectsIso _ e.inv _).1 hPp)

/-- In an elementary distinguished square the base change of `f` to a scheme is étale. -/
private theorem isEtale_pullback_snd_of_isElementaryDistinguishedSquare
    (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {a : BigFppfOver B S hS} (x : yoneda.obj a ⟶ W) : IsEtale B S hS (pullback.snd f x) :=
  have hV := h.isAlgebraicSpace
  have ha := isAlgebraicSpace_yoneda B S hS a
  isEtale_of_isPullback B S hS (X := ⟨V, hV⟩) (Y := ⟨W, hW⟩) (Z := ⟨yoneda.obj a, ha⟩)
    (X' := ⟨pullback f x, isAlgebraicSpace_pullback B S hS f x hV ha hW⟩)
    (ObjectProperty.homMk (pullback.fst f x)) (ObjectProperty.homMk (pullback.snd f x))
    (ObjectProperty.homMk f) (ObjectProperty.homMk x)
    (IsPullback.of_map_of_faithful (F := ObjectProperty.ι (fun F :
      (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F))
      (IsPullback.of_hasPullback f x)) h.isEtale

/-- The base change of an elementary distinguished square to a scheme `a` is refined by an étale
covering of `a` by two schemes. -/
private theorem exists_etaleCovering_of_isElementaryDistinguishedSquare
    (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {a : BigFppfOver B S hS} (x : yoneda.obj a ⟶ W) :
    ∃ (A : ULift.{u} Bool → BigFppfOver B S hS) (u : ∀ i, A i ⟶ a)
      (b₀ : yoneda.obj (A ⟨false⟩) ⟶ U₀.toFunctor) (b₁ : yoneda.obj (A ⟨true⟩) ⟶ V),
      (∀ i, _root_.AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map (u i))) ∧
      (∀ y : (BigFppfOver.toScheme B S hS).obj a,
        ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (u i))) ∧
      b₀ ≫ U₀.ι = yoneda.map (u ⟨false⟩) ≫ x ∧ b₁ ≫ f = yoneda.map (u ⟨true⟩) ≫ x := by
  have hr := h.isOpenSubspace.2.rep
  have hP := isAlgebraicSpace_pullback B S hS f x h.isAlgebraicSpace
    (isAlgebraicSpace_yoneda B S hS a) hW
  obtain ⟨A₁, α, hαs, hαe⟩ := hP.exists_atlas
  let u₁ : A₁ ⟶ a := yoneda.preimage (α ≫ pullback.snd f x)
  have hu₁ : yoneda.map u₁ = α ≫ pullback.snd f x := yoneda.map_preimage _
  have hpts : (⋃ i, Set.range (pointsMap B S hS _ (yoneda.map
      ((fun | ⟨false⟩ => hr.snd x | ⟨true⟩ => u₁ : ∀ i : ULift.{u} Bool,
        (fun | ⟨false⟩ => hr.pullback x | ⟨true⟩ => A₁ : ULift.{u} Bool → _) i ⟶ a) i)))) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ?_
    rcases points_covered_by_open_or_etale B S hS hW U₀ f h (pointsMap B S hS _ x y) with
      ⟨z, hz⟩ | ⟨v, hv⟩
    · obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS (hr.isPullback x) z y hz
      exact ⟨⟨false⟩, w, hw⟩
    · obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback f x) v y hv
      obtain ⟨t, ht⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS _ hP A₁ α).1 hαs w
      exact ⟨⟨true⟩, t, (congrArg (pointsMap B S hS _ · t) hu₁).trans
        ((pointsMap_comp_apply B S hS α _ t).trans ((congrArg _ ht).trans hw))⟩
  refine ⟨_, _, hr.fst x, α ≫ pullback.fst f x, ?_,
    scheme_family_jointly_surjective_of_points B S hS _ a _ hpts, hr.w x, ?_⟩
  · rintro ⟨_ | _⟩
    · have : _root_.AlgebraicGeometry.IsOpenImmersion
          ((BigFppfOver.toScheme B S hS).map (hr.snd x)) :=
        h.isOpenSubspace.2.property_snd x
      exact inferInstanceAs (_root_.AlgebraicGeometry.Etale
        ((BigFppfOver.toScheme B S hS).map (hr.snd x)))
    · exact (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ u₁).1
        (hu₁ ▸ isEtale_pullback_snd_of_isElementaryDistinguishedSquare hW h x _ α hαe)
  · rw [hu₁, Category.assoc, Category.assoc, pullback.condition]

/-- The subfunctor glued from closed subspaces is a closed subspace of `W`. -/
theorem isClosedSubspace_squareGlue (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₀ : IsClosedSubspace B S hS T₀)
    (hT₂ : IsClosedSubspace B S hS T₂)
    (hcompat : ∀ (Y : BigFppfOver B S hS) (a : U₀.toFunctor.obj (op Y)) (b : V.obj (op Y)),
      U₀.ι.app (op Y) a = f.app (op Y) b → (a ∈ T₀.obj (op Y) ↔ b ∈ T₂.obj (op Y))) :
    IsClosedSubspace B S hS (squareGlue B S hS U₀ f T₀ T₂) := by
  have hT := isSheaf_squareGlue hW h hT₀ hT₂
  have hc₀ : IsClosedImmersion B S hS ((squareGlue B S hS U₀ f T₀ T₂).preimage U₀.ι).ι := by
    rw [preimage_ι_squareGlue hW h hT₂ hcompat]; exact hT₀.2
  have hc₂ : IsClosedImmersion B S hS ((squareGlue B S hS U₀ f T₀ T₂).preimage f).ι := by
    rw [preimage_squareGlue hW h hT₂ hcompat]; exact hT₂.2
  have : MorphismProperty.RespectsIso (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) := MorphismProperty.RespectsIso.inverseImage _ _
  have hci : IsClosedImmersion B S hS (squareGlue B S hS U₀ f T₀ T₂).ι := by
    refine (MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd _ _).2 fun a x ↦ ?_
    obtain ⟨A, u, b₀, b₁, hu, hcov, hb₀, hb₁⟩ :=
      exists_etaleCovering_of_isElementaryDistinguishedSquare hW h x
    refine isClosedImmersion_pullback_snd_of_etaleCovering hW hT x u hu hcov ?_
    rintro ⟨_ | _⟩
    exacts [⟨_, _, b₀, hc₀, hb₀⟩, ⟨_, _, b₁, hc₂, hb₁⟩]
  exact ⟨isAlgebraicSpace_of_relativelyRepresentable B S hS _ hci.rep hW, hci⟩

end Closed

section FinitePresentation

variable {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An inclusion of subsheaves of a sheaf `G` over `W` can be checked over `U₀` and over `V`. -/
theorem le_of_isElementaryDistinguishedSquare (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (φ : G ⟶ W)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) {A A' : Subfunctor G}
    (hA' : Presheaf.IsSheaf (BigFppfOver.topology B S hS) A'.toFunctor)
    (h₀ : ∀ (Y : BigFppfOver B S hS) (y : G.obj (op Y)), y ∈ A.obj (op Y) →
      φ.app (op Y) y ∈ U₀.obj (op Y) → y ∈ A'.obj (op Y))
    (h₂ : ∀ (Y : BigFppfOver B S hS) (y : G.obj (op Y)) (v : V.obj (op Y)),
      y ∈ A.obj (op Y) → f.app (op Y) v = φ.app (op Y) y → y ∈ A'.obj (op Y)) :
    A ≤ A' := by
  refine le_of_isFppfCovering B S hS
    (isFppfCovering_elementaryDistinguishedSquare B S hS hW U₀ f h) φ hG hA' ?_
  rintro (_ | _) Y y η hy hη
  · exact h₀ Y y hy (hη ▸ η.2)
  · exact h₂ Y y η hy hη

/-- A property which respects isomorphisms holds for the second projection of the chosen fibre
product if it does for that of another one. -/
private theorem prop_pullback_snd_of_isPullback {P : MorphismProperty (AlgebraicSpaces B S hS)}
    [P.RespectsIso] {X Y Z Q : AlgebraicSpaces B S hS} {a : Q ⟶ X} {b : Q ⟶ Y} {g : X ⟶ Z}
    {k : Y ⟶ Z} (hsq : IsPullback a b g k) (hb : P b) : P (pullback.snd g k) := by
  refine (MorphismProperty.cancel_left_of_respectsIso P hsq.isoPullback.hom _).1 ?_
  rw [hsq.isoPullback_hom_snd]
  exact hb

/-- Let the preimage of a closed subspace `T ⊆ W` along `m : k ⟶ W` be of finite presentation.  Then
so is the base change of `T` to `k`. -/
private theorem isLocallyOfFinitePresentation_pullback_snd (hW : IsAlgebraicSpace B S hS W)
    {T : Subfunctor W} (hT : IsAlgebraicSpace B S hS T.toFunctor)
    {k : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hk : IsAlgebraicSpace B S hS k) (m : k ⟶ W)
    {T' : Subfunctor k} (hpre : T.preimage m = T') (hT' : IsAlgebraicSpace B S hS T'.toFunctor)
    (hf : IsFinitePresentation B S hS T'.ι) :
    IsLocallyOfFinitePresentation B S hS (pullback.snd
      (ObjectProperty.homMk T.ι : (⟨_, hT⟩ : AlgebraicSpaces B S hS) ⟶ ⟨W, hW⟩)
      (ObjectProperty.homMk m : (⟨k, hk⟩ : AlgebraicSpaces B S hS) ⟶ ⟨W, hW⟩)).hom := by
  subst hpre
  have hsq : IsPullback
      (ObjectProperty.homMk (T.fromPreimage m) :
        (⟨(T.preimage m).toFunctor, hT'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨_, hT⟩)
      (ObjectProperty.homMk (T.preimage m).ι : _ ⟶ (⟨k, hk⟩ : AlgebraicSpaces B S hS))
      (ObjectProperty.homMk T.ι : _ ⟶ (⟨W, hW⟩ : AlgebraicSpaces B S hS))
      (ObjectProperty.homMk m) :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι (fun F :
      (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F))
      (Subfunctor.isPullback_preimage m T)
  let P : MorphismProperty (AlgebraicSpaces B S hS) := fun _ _ g ↦
    IsLocallyOfFinitePresentation B S hS g.hom
  have : P.IsLocalAtTarget (Topology.fppf.precoverage.{u, 0} B S hS) :=
    isLocallyOfFinitePresentation_isLocalAtTarget_fppf B S hS
  exact prop_pullback_snd_of_isPullback (P := P) hsq hf.1

/-- If `T₀` and `T₂` are of finite presentation, then so is the glued closed subspace. -/
theorem isFinitePresentation_squareGlue (hW : IsAlgebraicSpace B S hS W)
    {U₀ : Subfunctor W} {f : V ⟶ W} (h : IsElementaryDistinguishedSquare B S hS hW U₀ f)
    {T₀ : Subfunctor U₀.toFunctor} {T₂ : Subfunctor V} (hT₀ : IsClosedSubspace B S hS T₀)
    (hT₂ : IsClosedSubspace B S hS T₂)
    (hcompat : ∀ (Y : BigFppfOver B S hS) (a : U₀.toFunctor.obj (op Y)) (b : V.obj (op Y)),
      U₀.ι.app (op Y) a = f.app (op Y) b → (a ∈ T₀.obj (op Y) ↔ b ∈ T₂.obj (op Y)))
    (hT₀f : IsFinitePresentation B S hS T₀.ι) (hT₂f : IsFinitePresentation B S hS T₂.ι) :
    IsFinitePresentation B S hS (squareGlue B S hS U₀ f T₀ T₂).ι := by
  have hcl := isClosedSubspace_squareGlue hW h hT₀ hT₂ hcompat
  let ιa : (⟨_, hcl.1⟩ : AlgebraicSpaces B S hS) ⟶ ⟨W, hW⟩ := ObjectProperty.homMk (Subfunctor.ι _)
  refine (isFinitePresentation_iff_isLocallyOfFinitePresentation B S hS ιa hcl.2).2 ?_
  let P : MorphismProperty (AlgebraicSpaces B S hS) := fun _ _ g ↦
    IsLocallyOfFinitePresentation B S hS g.hom
  have : P.IsLocalAtTarget (Topology.fppf.precoverage.{u, 0} B S hS) :=
    isLocallyOfFinitePresentation_isLocalAtTarget_fppf B S hS
  let Q (j : Bool) : AlgebraicSpaces B S hS :=
    ⟨(fun | false => U₀.toFunctor | true => V : Bool → _) j,
      by cases j; exacts [h.isOpenSubspace.1, h.isAlgebraicSpace]⟩
  let e (j : Bool) : Q j ⟶ ⟨W, hW⟩ := ObjectProperty.homMk ((fun | false => U₀.ι | true => f :
    ∀ j, (fun | false => U₀.toFunctor | true => V : Bool → _) j ⟶ W) j)
  have hR : Presieve.ofArrows Q e ∈ Topology.fppf.precoverage.{u, 0} B S hS ⟨W, hW⟩ :=
    ⟨Bool, Q, e, rfl, hW, fun j ↦ (Q j).property,
      isFppfCovering_elementaryDistinguishedSquare B S hS hW U₀ f h⟩
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (P := P) hR ?_
  rintro Z g _ ⟨_ | _⟩
  · exact isLocallyOfFinitePresentation_pullback_snd hW hcl.1 h.isOpenSubspace.1 U₀.ι
      (preimage_ι_squareGlue hW h hT₂ hcompat) hT₀.1 hT₀f
  · exact isLocallyOfFinitePresentation_pullback_snd hW hcl.1 h.isAlgebraicSpace f
      (preimage_squareGlue hW h hT₂ hcompat) hT₂.1 hT₂f

end FinitePresentation

end AlgebraicGeometry.Space
