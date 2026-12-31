/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/FlatPullbackStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The stalks of a homomorphism of modules after a flat pullback

Let `f : X ⟶ Y` be a flat morphism of schemes and `φ : M ⟶ N` a homomorphism of
`𝒪_Y`-modules.  For `x : X` the stalk of `f^*M` at `x` is `𝒪_{X,x} ⊗ M_{f(x)}`, over the faithfully
flat map `𝒪_{Y,f(x)} → 𝒪_{X,x}`.  Hence the stalk of `f^*φ` at `x` is injective, or surjective, if
and only if that of `φ` at `f(x)` is.

## Main results

* `AlgebraicGeometry.injective_stalkMap_modulePullback_iff` and
  `AlgebraicGeometry.surjective_stalkMap_modulePullback_iff`: the statements on stalks.
* `AlgebraicGeometry.Scheme.Modules.mono_pullback_map_of_flat`: the pullback along a flat morphism
  preserves monomorphisms.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.ModuleSkyscraper RingedSpaceModuleAdjunction
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- Let `a` be a linear map over `R` and `b` one over a faithfully flat `R`-algebra `S`.  If `b` is
isomorphic to `S ⊗ a`, then `b` is injective, or surjective, if and only if `a` is. -/
private theorem injective_iff_and_surjective_iff_of_baseChange {R S M M' N N' : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
    (a : M →ₗ[R] M') (b : N →ₗ[S] N') (E : N ≃ₗ[S] S ⊗[R] M) (E' : N' ≃ₗ[S] S ⊗[R] M')
    (h : ∀ n, E' (b n) = a.baseChange S (E n)) :
    (Function.Injective b ↔ Function.Injective a) ∧
      (Function.Surjective b ↔ Function.Surjective a) := by
  have hb : ⇑b = ⇑E'.symm ∘ ⇑(a.baseChange S) ∘ ⇑E := funext fun n ↦ by
    simp only [Function.comp_apply, ← h n, E'.symm_apply_apply]
  constructor
  · rw [hb, EquivLike.comp_injective, EquivLike.injective_comp]
    exact Module.FaithfullyFlat.lTensor_injective_iff_injective R S a
  · rw [hb, EquivLike.comp_surjective, EquivLike.surjective_comp]
    exact Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S a

section Ringed

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  {G H : _root_.SheafOfModules.{u} (structureSheafRing Y)} (φ : G ⟶ H)

/-- The map `f^*φ` sends the image of a section `s` of `G` to the image of `φ s`. -/
private theorem modulePullback_map_unit_app (V : Opens Y.carrier) (s : G.val.obj (op V)) :
    (((modulePullback f).map φ).val.app (op ((opensMap f).obj V))).hom
        (((modulePullbackPushforwardAdjunction f).unit.app G).val.app (op V) s) =
      ((modulePullbackPushforwardAdjunction f).unit.app H).val.app (op V)
        ((φ.val.app (op V)).hom s) :=
  congrArg (fun r : G ⟶ (modulePushforward f).obj ((modulePullback f).obj H) ↦
    (r.val.app (op V)).hom s) ((modulePullbackPushforwardAdjunction f).unit_naturality φ)

/-- The stalk of `f^*φ` at `x` sends the germ of the image of a section `s` of `G` to the germ of
the image of `φ s`. -/
private theorem stalkMapLinear_modulePullback_germ (x : X) (V : Opens Y.carrier)
    (hxV : x ∈ (opensMap f).obj V) (s : G.val.obj (op V)) :
    stalkMapLinear (R := X.presheaf) (M := ((modulePullback f).obj G).val)
        (N := ((modulePullback f).obj H).val) ((modulePullback f).map φ).val x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((modulePullback f).obj G).val.presheaf
          ((opensMap f).obj V) x hxV
          (((modulePullbackPushforwardAdjunction f).unit.app G).val.app (op V) s)) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((modulePullback f).obj H).val.presheaf
        ((opensMap f).obj V) x hxV
        (((modulePullbackPushforwardAdjunction f).unit.app H).val.app (op V)
          ((φ.val.app (op V)).hom s)) := by
  rw [← modulePullback_map_unit_app f φ V s]
  exact stalkMapLinear_germ (R := X.presheaf) (M := ((modulePullback f).obj G).val)
    (N := ((modulePullback f).obj H).val) ((modulePullback f).map φ).val x
    ((opensMap f).obj V) hxV _

/-- The stalk of `f^*φ` at `x` is the extension of scalars of the stalk of `φ` at `f x`. -/
private theorem exists_linearEquiv_stalkMapLinear_modulePullback (x : X) :
    letI : Algebra (Y.presheaf.stalk (f.hom.base x)) (X.presheaf.stalk x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    ∃ (E : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ((modulePullback f).obj G).val.presheaf x
          ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x ⊗[Y.presheaf.stalk (f.hom.base x)]
            TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf (f.hom.base x))
      (E' : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ((modulePullback f).obj H).val.presheaf x
          ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x ⊗[Y.presheaf.stalk (f.hom.base x)]
            TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) H.val.presheaf (f.hom.base x)),
      ∀ n, E' (stalkMapLinear (R := X.presheaf) (M := ((modulePullback f).obj G).val)
          (N := ((modulePullback f).obj H).val) ((modulePullback f).map φ).val x n) =
        (stalkMapLinear (R := Y.presheaf) (M := G.val) (N := H.val) φ.val
          (f.hom.base x)).baseChange (X.presheaf.stalk x) (E n) := by
  let : Algebra (Y.presheaf.stalk (f.hom.base x)) (X.presheaf.stalk x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  obtain ⟨E, hE⟩ := exists_modulePullbackStalkLinearEquiv f G x
  obtain ⟨E', hE'⟩ := exists_modulePullbackStalkLinearEquiv f H x
  refine ⟨E, E', fun n ↦ ?_⟩
  suffices h : E'.toLinearMap ∘ₗ stalkMapLinear (R := X.presheaf)
      (M := ((modulePullback f).obj G).val) (N := ((modulePullback f).obj H).val)
      ((modulePullback f).map φ).val x ∘ₗ E.symm.toLinearMap =
      (stalkMapLinear (R := Y.presheaf) (M := G.val) (N := H.val) φ.val
        (f.hom.base x)).baseChange (X.presheaf.stalk x) by
    simpa using LinearMap.congr_fun h (E n)
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring
    (LinearMap.ext fun m ↦ ?_))
  obtain ⟨V, hxV, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) G.val.presheaf m
  have h₂ := stalkMapLinear_germ (R := Y.presheaf) (M := G.val) (N := H.val) φ.val
    (f.hom.base x) V hxV s
  have h₃ := E.symm_apply_eq.mpr (hE V hxV s).symm
  exact (congrArg (fun z ↦ E' (stalkMapLinear (R := X.presheaf)
    (M := ((modulePullback f).obj G).val) (N := ((modulePullback f).obj H).val)
    ((modulePullback f).map φ).val x z)) h₃).trans ((congrArg E'
      (stalkMapLinear_modulePullback_germ f φ x V hxV s)).trans
      ((hE' V hxV _).trans (congrArg (fun z ↦ (1 : X.presheaf.stalk x) ⊗ₜ z) h₂.symm)))

/-- If the map of local rings at `x` is faithfully flat, then the stalk of `f^*φ` at `x` is
injective, or surjective, if and only if that of `φ` at `f x` is. -/
private theorem injective_iff_and_surjective_iff_stalkMapLinear (x : X)
    (hff : (f.hom.stalkMap x).hom.FaithfullyFlat) :
    (Function.Injective (stalkMapLinear (R := X.presheaf)
        (M := ((modulePullback f).obj G).val) (N := ((modulePullback f).obj H).val)
        ((modulePullback f).map φ).val x) ↔
      Function.Injective (stalkMapLinear (R := Y.presheaf)
        (M := G.val) (N := H.val) φ.val (f.hom.base x))) ∧
    (Function.Surjective (stalkMapLinear (R := X.presheaf)
        (M := ((modulePullback f).obj G).val) (N := ((modulePullback f).obj H).val)
        ((modulePullback f).map φ).val x) ↔
      Function.Surjective (stalkMapLinear (R := Y.presheaf)
        (M := G.val) (N := H.val) φ.val (f.hom.base x))) := by
  let : Algebra (Y.presheaf.stalk (f.hom.base x)) (X.presheaf.stalk x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f.hom.base x)) (X.presheaf.stalk x) := hff
  obtain ⟨E, E', h⟩ := exists_linearEquiv_stalkMapLinear_modulePullback f φ x
  exact injective_iff_and_surjective_iff_of_baseChange _ _ E E' h

end Ringed

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]

/-- For a flat morphism `f`, the stalk of `f^*φ` at `x` is injective if and only if that of `φ` at
`f x` is. -/
theorem injective_stalkMap_modulePullback_iff {M N : Y.Modules} (φ : M ⟶ N) (x : X) :
    Function.Injective (SheafOfModules.stalkMap X.ringCatSheaf x
        ((Scheme.Modules.pullback f).map φ)) ↔
      Function.Injective (SheafOfModules.stalkMap Y.ringCatSheaf (f.base x) φ) :=
  (injective_iff_and_surjective_iff_stalkMapLinear f.toLRSHom.toShHom φ x
    (Flat.faithfullyFlat_stalkMap f x)).1

/-- For a flat morphism `f`, the stalk of `f^*φ` at `x` is surjective if and only if that of `φ` at
`f x` is. -/
theorem surjective_stalkMap_modulePullback_iff {M N : Y.Modules} (φ : M ⟶ N) (x : X) :
    Function.Surjective (SheafOfModules.stalkMap X.ringCatSheaf x
        ((Scheme.Modules.pullback f).map φ)) ↔
      Function.Surjective (SheafOfModules.stalkMap Y.ringCatSheaf (f.base x) φ) :=
  (injective_iff_and_surjective_iff_stalkMapLinear f.toLRSHom.toShHom φ x
    (Flat.faithfullyFlat_stalkMap f x)).2

namespace Scheme.Modules

/-- The pullback along a flat morphism of schemes preserves monomorphisms of modules.  See also
[EGA, 0 6.7.8]. -/
theorem mono_pullback_map_of_flat {M N : Y.Modules} (φ : M ⟶ N) (hφ : Mono φ) :
    Mono ((Scheme.Modules.pullback f).map φ) :=
  (SheafOfModules.mono_iff_injective_stalkMap _).2 fun x ↦
    (injective_stalkMap_modulePullback_iff f φ x).2
      ((SheafOfModules.mono_iff_injective_stalkMap φ).1 hφ (f.base x))

end Scheme.Modules

end AlgebraicGeometry
