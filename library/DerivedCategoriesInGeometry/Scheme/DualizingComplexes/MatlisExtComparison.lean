/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/MatlisExtComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds

/-!
# Matlis duality and Ext into a normalized dualizing complex

Let `(A, 𝔪, κ)` be a Noetherian local ring with normalized dualizing complex `ω`, and let `E` be an
injective hull of `κ`.  On modules `N` of finite length there is a natural isomorphism
`Ext^0_A(N, ω) ≅ Hom_A(N, E)`.

## Main results

* `Dualizing.exists_naturalMatlisExtComparison`: the natural isomorphism exists.
* `Dualizing.bijective_extComparison_quotientMaximalIdealPowerTorsion`: in negative degrees, `Ext`
  of a finite module is `Ext` of its quotient by the `𝔪`-power torsion.

## References

* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0AW0](https://stacks.math.columbia.edu/tag/0AW0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- `Dualizing.extPrecomp` is composition with the map of single complexes. -/
private lemma extPrecomp_apply_comp {A : Type u} [CommRing A]
    {N N' : Type (max v u)} [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A N'] (f : N →ₗ[A] N')
    (ω : DerivedCategory (ModuleCat.{max v u} A)) (i : ℤ)
    (x : DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A N')) ω i) :
    extPrecomp f ω i x =
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map (ModuleCat.ofHom f) ≫ x := by
  change (ShiftedHom.mk₀ 0 rfl _).comp x (add_zero i) = _
  exact ShiftedHom.mk₀_comp _ _ _ _

/-- The isomorphism `Ext^0(N, ω) ≃ Hom(N, E)` induced by an isomorphism of `RHom(-, ω)` with Matlis
duality. -/
private noncomputable def finiteLengthExtMatlisEquiv
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (E : Type (max v u)) [AddCommGroup E] [Module A E]
    (e : derivedHomFiniteLengthFunctor A ω ≅
      matlisDualFiniteLengthFunctor A (ModuleCat.of A E))
    (N : Type (max v u)) [AddCommGroup N] [Module A N]
    (hN : IsFiniteLength A N) :
    DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A N)) ω 0 ≃ₗ[A] (N →ₗ[A] E) := by
  let Ncat : FiniteLengthModules.{u, v} A := ⟨ModuleCat.of A N, hN⟩
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
    (ModuleCat.of A N)
  let D := (dualizingDerivedHomFunctor A ω).obj (.op X)
  let Ecat : ModuleCat.{max v u} A := ModuleCat.of A E
  let H : ModuleCat.{max v u} A :=
    (MonoidalClosed.internalHom.obj (Opposite.op (ModuleCat.of A N))).obj Ecat
  let eD : D ≅ (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj H :=
    e.app (Opposite.op Ncat)
  let h0 := DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0
  let e0 := h0.mapIso eD ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{max v u} A) 0).app H
  let eH : (H : Type (max v u)) ≃ₗ[A] (N →ₗ[A] E) :=
    ModuleCat.homLinearEquiv (M := ModuleCat.of A N) (N := Ecat) (S := A)
  exact (extIntoOmegaAtLinearEquiv A ω 0 (ModuleCat.of A N)).trans
    (e0.toLinearEquiv.trans eH)

/-- An isomorphism of `RHom(-, ω)` with Matlis duality is natural on cohomology in degree zero. -/
private lemma homologyMap_matlisDual_naturality
    (A : Type u) [CommRing A]
    (ω : DerivedCategory (ModuleCat.{max v u} A)) (E : ModuleCat.{max v u} A)
    (e : derivedHomFiniteLengthFunctor A ω ≅ matlisDualFiniteLengthFunctor A E)
    {N N' : FiniteLengthModules.{u, v} A} (f : N ⟶ N')
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).obj
      ((derivedHomFiniteLengthFunctor A ω).obj (.op N'))) :
    let h0 := DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0
    let a := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{max v u} A) 0).hom
    let H (N : FiniteLengthModules.{u, v} A) := (MonoidalClosed.internalHom.obj (.op N.obj)).obj E
    a.app (H N) (h0.map (e.hom.app (.op N))
        (h0.map ((derivedHomFiniteLengthFunctor A ω).map f.op) y)) =
      (MonoidalClosed.internalHom.map f.hom.op).app E
        (a.app (H N') (h0.map (e.hom.app (.op N')) y)) := by
  intro h0 a H
  have hn := ConcreteCategory.congr_hom (congrArg h0.map (e.hom.naturality f.op)) y
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hn
  rw [hn]
  exact ConcreteCategory.congr_hom
    (a.naturality ((MonoidalClosed.internalHom.map f.hom.op).app E)) (h0.map (e.hom.app (.op N')) y)

/-- The isomorphism `Ext^0(N, ω) ≃ Hom(N, E)` is natural in `N`. -/
private lemma finiteLengthExtMatlisEquiv_naturality
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (E : Type (max v u)) [AddCommGroup E] [Module A E]
    (e : derivedHomFiniteLengthFunctor A ω ≅
      matlisDualFiniteLengthFunctor A (ModuleCat.of A E))
    {N N' : Type (max v u)} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    (hN : IsFiniteLength A N) (hN' : IsFiniteLength A N') (f : N →ₗ[A] N')
    (x : DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A N')) ω 0) :
    finiteLengthExtMatlisEquiv A ω E e N hN (extPrecomp f ω 0 x) =
      (finiteLengthExtMatlisEquiv A ω E e N' hN' x).comp f := by
  let Ncat : FiniteLengthModules.{u, v} A := ⟨ModuleCat.of A N, hN⟩
  let N'cat : FiniteLengthModules.{u, v} A := ⟨ModuleCat.of A N', hN'⟩
  let fcat : Ncat ⟶ N'cat := ObjectProperty.homMk (ModuleCat.ofHom f)
  have h := homologyMap_matlisDual_naturality A ω (ModuleCat.of A E) e fcat
    (extIntoOmegaAtLinearEquiv A ω 0 (ModuleCat.of A N') x)
  rw [extPrecomp_apply_comp]
  refine (congrArg (fun y ↦ ModuleCat.homLinearEquiv (S := A) (M := ModuleCat.of A N)
    (N := ModuleCat.of A E)
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{max v u} A) 0).hom.app _
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).map
        (e.hom.app (.op Ncat)) y)))
    (extIntoOmegaAtLinearEquiv_naturality ..)).trans ?_
  exact congrArg (ModuleCat.homLinearEquiv (S := A) (M := ModuleCat.of A N)
    (N := ModuleCat.of A E)) h

/-- For a normalized dualizing complex and an injective hull of the residue field, the
degree-zero Matlis comparison exists naturally on finite-length modules. -/
lemma exists_naturalMatlisExtComparison
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (hω : IsNormalizedDualizingComplex ω)
    (E : Type (max v u)) [AddCommGroup E] [Module A E]
    (j : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (ResidueField A)) ⟶ ModuleCat.of A E) [Mono j]
    (hj : Module.IsInjectiveHull j) :
    Nonempty (NaturalMatlisExtComparison A ω E) := by
  obtain ⟨e⟩ := derivedHomFiniteLengthIsoMatlisDual A ω hω (ModuleCat.of A E) j hj
  exact ⟨{
    equiv := fun N _ _ hN ↦ (finiteLengthExtMatlisEquiv A ω E e N hN).toAddEquiv
    naturality := fun _ _ _ _ _ _ hN hN' f x ↦
      finiteLengthExtMatlisEquiv_naturality A ω E e hN hN' f x }⟩

/-- Below degree zero, the canonical Ext comparison after removing maximal-ideal-power torsion
is an isomorphism. -/
lemma bijective_extComparison_quotientMaximalIdealPowerTorsion
    (A : Type u) (M : Type (max v u)) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (hω : IsNormalizedDualizingComplex ω)
    (i : ℤ) (hi : i < 0) :
    Function.Bijective (extComparison M ω i) :=
  extComparison_bijective_of_torsion_vanishing ω i
    (finiteLength_ext_subsingleton_of_ne_zero ω hω
      (isFiniteLength_maximalIdealPowerTorsion A M) (by lia))
    (finiteLength_ext_subsingleton_of_ne_zero ω hω
      (isFiniteLength_maximalIdealPowerTorsion A M) (by lia))

end Dualizing
