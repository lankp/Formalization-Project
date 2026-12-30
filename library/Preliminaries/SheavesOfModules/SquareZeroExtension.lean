/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/SquareZeroExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.MoreOnAlgebra.Smooth.SqZeroAlgebra
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The square-zero extension of a sheaf of commutative rings by a sheaf of modules

For a sheaf of commutative rings `O` on a topological space `Z` and a sheaf of `O`-modules `N`,
the sections of `O` and of `N` over an open `V` assemble into the trivial square-zero extension
`O(V) ⋉ N(V)`, and these form a sheaf of commutative rings on `Z`, written `O ⋉ N` below.

The point of the construction is that a relative derivation of `O` with values in `N` is the same
thing as a section of the projection `O ⋉ N ⟶ O` which is trivial on the base: the Leibniz rule
is exactly multiplicativity of `a ↦ (a, d a)`. Combined with an adjunction, this turns a statement
about derivations into a statement about morphisms of sheaves of rings, which is how
`AlgebraicGeometry.SheafOfModules.isInverseImageDerivationComparison` is proved.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.sqZeroPresheaf`: the presheaf of commutative rings
  `V ↦ O(V) ⋉ N(V)`.
* `AlgebraicGeometry.SheafOfModules.sectionRestrict`: the restriction maps of `N`, as additive
  maps between the plain section groups.

## Main results

* `AlgebraicGeometry.SheafOfModules.sqZeroPresheaf_isSheaf`: the square-zero extension is a
  sheaf, because a section of it is a pair of sections and restriction acts componentwise.

## Implementation notes

The pure-algebra half of the construction — the square-zero extension of one commutative ring by
one module, a map satisfying the Leibniz rule read as a ring homomorphism into it, and its
functoriality — is `DCAG.Smooth.sqZeroRingHom` and `DCAG.Smooth.sqZeroMap` of
`Preliminaries.MoreOnAlgebra.Smooth.SqZeroAlgebra`, which this file imports rather than
repeating. The construction here is the general one: the square-zero extension of the structure
sheaf of a scheme, `DCAG.Smooth.sqZeroSheaf`, is this one at `O := X.sheaf` and is defined as
such.

Two instances are supplied that Mathlib's do not cover. Mathlib has
`Module (R.obj X) (M.obj X)` for `M : PresheafOfModules (R ⋙ forget₂ CommRingCat RingCat)`, but
here the ring presheaf arrives as `(underlyingRingSheaf O).obj`, which is only *definitionally*
`O.obj ⋙ forget₂ _ _`, so instance search cannot see it; `sqZeroPresheaf` needs the module
structure over the commutative ring of sections to form the square-zero extension at all. They
are `scoped` to `AlgebraicGeometry.SheafOfModules` so that they are active exactly where that
spelling is used. `DCAG.Smooth.moduleMulOpposite`, the action of the opposite ring that
`TrivSqZeroExt.commRing` asks for, is a local instance of its own file and has to be re-enabled
here.

The second components of sections are carried in two definitionally equal spellings,
`N.val.obj V` and `N.val.presheaf.obj V`. Restriction is packaged as `sectionRestrict` in the
first spelling, which is the one the derivations use, while the sheaf condition has to be stated
in the second, which is the one carrying a genuine functor and hence Mathlib's gluing lemma. Both
forms of the component lemma for restriction are therefore provided.

## References

* [Stacks Project, Tag 08RR](https://stacks.math.columbia.edu/tag/08RR)
-/

@[expose] public section

open CategoryTheory PresheafOfModules TopologicalSpace
attribute [local instance] DCAG.Smooth.isCentralScalarMulOpposite
open CategoryTheory.Functor
open DCAG.Smooth

universe u

namespace AlgebraicGeometry.SheafOfModules

attribute [local instance] DCAG.Smooth.moduleMulOpposite

variable {Z : TopCat.{u}} {O : TopCat.Sheaf CommRingCat.{u} Z}
    {N : _root_.SheafOfModules.{u} (underlyingRingSheaf O)}

/-- The sections of a sheaf of modules over `O` form a module over the commutative ring of
sections of `O`. Mathlib's instance is stated for a presheaf of modules over `R ⋙ forget₂ _ _`,
which `(underlyingRingSheaf O).obj` only matches up to unfolding, so instance search misses
it. -/
scoped instance moduleSections (V : (Opens Z)ᵒᵖ) : Module ↥(O.obj.obj V) ↥(N.val.obj V) :=
  (N.val.obj V).isModule

/-- `AlgebraicGeometry.SheafOfModules.moduleSections` at the other spelling of the sections of a
sheaf of modules, the one used by its underlying presheaf of abelian groups. -/
scoped instance modulePresheafSections (V : (Opens Z)ᵒᵖ) :
    Module ↥(O.obj.obj V) ↥(N.val.presheaf.obj V) :=
  (N.val.obj V).isModule

variable (N) in
/-- Restriction of sections of a sheaf of modules, as an additive map between the plain section
groups. -/
noncomputable def sectionRestrict {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V') :
    ↥(N.val.obj V) →+ ↥(N.val.obj V') :=
  (N.val.presheaf.map h).hom

/-- Restriction along the identity is the identity. -/
theorem sectionRestrict_id_apply (V : (Opens Z)ᵒᵖ) (m : ↥(N.val.obj V)) :
    sectionRestrict N (𝟙 V) m = m := by
  change (N.val.presheaf.map (𝟙 V)).hom m = m
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem sectionRestrict_comp_apply {V V' V'' : (Opens Z)ᵒᵖ} (h : V ⟶ V') (h' : V' ⟶ V'')
    (m : ↥(N.val.obj V)) :
    sectionRestrict N (h ≫ h') m = sectionRestrict N h' (sectionRestrict N h m) := by
  change (N.val.presheaf.map (h ≫ h')).hom m = _
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- Restriction of sections is semilinear over the restriction map of `O`. -/
theorem sectionRestrict_smul {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V')
    (r : ↥(O.obj.obj V)) (m : ↥(N.val.obj V)) :
    sectionRestrict N h (r • m) = (O.obj.map h).hom r • sectionRestrict N h m :=
  N.val.map_smul h r m

variable (O N)

/-- The presheaf of commutative rings whose sections over an open `V` are the trivial square-zero
extension of `O(V)` by `N(V)`. -/
noncomputable def sqZeroPresheaf : (Opens Z)ᵒᵖ ⥤ CommRingCat.{u} where
  obj V := CommRingCat.of (TrivSqZeroExt ↥(O.obj.obj V) ↥(N.val.obj V))
  map h := CommRingCat.ofHom (sqZeroMap (O.obj.map h).hom
    (sectionRestrict N h) (sectionRestrict_smul h))
  map_id V := CommRingCat.hom_ext (RingHom.ext fun x ↦ by
    refine TrivSqZeroExt.ext ?_ ?_
    · refine (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) (𝟙 V)) x).trans ?_
      simp
    · exact (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) (𝟙 V)) x).trans
        (sectionRestrict_id_apply V (TrivSqZeroExt.snd x)))
  map_comp h h' := CommRingCat.hom_ext (RingHom.ext fun x ↦ by
    refine TrivSqZeroExt.ext ?_ ?_
    · refine (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) (h ≫ h')) x).trans ?_
      refine Eq.trans ?_ (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) h') _).symm
      refine Eq.trans ?_ (congrArg (O.obj.map h').hom
        (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) h) x).symm)
      simp
    · refine (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) (h ≫ h')) x).trans ?_
      refine Eq.trans ?_ (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) h') _).symm
      refine Eq.trans ?_ (congrArg (sectionRestrict N h')
        (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) h) x).symm)
      exact sectionRestrict_comp_apply h h' (TrivSqZeroExt.snd x))

/-- The first component of a restriction in the square-zero extension. -/
@[simp]
theorem sqZeroPresheaf_map_fst {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V')
    (x : (sqZeroPresheaf O N).obj V) :
    (((sqZeroPresheaf O N).map h).hom x).fst = (O.obj.map h).hom x.fst :=
  sqZeroMap_fst _ _ (sectionRestrict_smul h) x

/-- The second component of a restriction in the square-zero extension, in the spelling used by
the underlying presheaf of abelian groups of `N`. -/
theorem sqZeroPresheaf_map_snd_presheaf {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V')
    (x : (sqZeroPresheaf O N).obj V) :
    (((sqZeroPresheaf O N).map h).hom x).snd = (N.val.presheaf.map h).hom x.snd :=
  sqZeroMap_snd _ _ (sectionRestrict_smul h) x

/-- **The square-zero extension of a sheaf of commutative rings by a sheaf of modules is a
sheaf.** A section of it is a pair of a section of `O` and a section of `N`, and restriction acts
componentwise, so a compatible family glues componentwise and uniquely. -/
theorem sqZeroPresheaf_isSheaf : TopCat.Presheaf.IsSheaf (sqZeroPresheaf O N) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hfst : TopCat.Presheaf.IsCompatible O.obj U (fun i ↦ (sf i).fst) := fun i j ↦ by
    have h := congrArg TrivSqZeroExt.fst (hsf i j)
    rwa [sqZeroPresheaf_map_fst, sqZeroPresheaf_map_fst] at h
  have hsnd : TopCat.Presheaf.IsCompatible N.val.presheaf U (fun i ↦ (sf i).snd) := fun i j ↦ by
    have h := congrArg TrivSqZeroExt.snd (hsf i j)
    rwa [sqZeroPresheaf_map_snd_presheaf, sqZeroPresheaf_map_snd_presheaf] at h
  have hO : TopCat.Presheaf.IsSheaf O.obj := O.property
  have hN : TopCat.Presheaf.IsSheaf N.val.presheaf := N.isSheaf
  obtain ⟨r, hr, hruniq⟩ := hO.isSheafUniqueGluing U _ hfst
  obtain ⟨m, hm, hmuniq⟩ := hN.isSheafUniqueGluing U _ hsnd
  refine ⟨TrivSqZeroExt.inl r + TrivSqZeroExt.inr m, fun i ↦ TrivSqZeroExt.ext ?_ ?_,
    fun s hs ↦ TrivSqZeroExt.ext ?_ ?_⟩
  · rw [sqZeroPresheaf_map_fst]
    exact (congrArg _ (fst_inl_add_inr r m)).trans (hr i)
  · rw [sqZeroPresheaf_map_snd_presheaf]
    exact (congrArg _ (snd_inl_add_inr r m)).trans (hm i)
  · refine (hruniq _ fun i ↦ ?_).trans (fst_inl_add_inr r m).symm
    rw [← sqZeroPresheaf_map_fst]
    exact congrArg TrivSqZeroExt.fst (hs i)
  · refine (hmuniq _ fun i ↦ ?_).trans (snd_inl_add_inr r m).symm
    rw [← sqZeroPresheaf_map_snd_presheaf]
    exact congrArg TrivSqZeroExt.snd (hs i)

end AlgebraicGeometry.SheafOfModules

end
