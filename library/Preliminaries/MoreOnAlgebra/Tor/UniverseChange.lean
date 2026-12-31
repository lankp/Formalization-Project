/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/Independence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Tor and changes of the ring and the universe

An exact functor that preserves projective objects and commutes with tensor products commutes with
Tor.  So the vanishing of Tor does not change under an isomorphism of rings, also if the rings lie
in different universes.

## Main definitions

* `RingTheory.TorIndependence.torMapIso`: an exact functor as above commutes with Tor.

## Main results

* `RingTheory.TorIndependence.isZero_tor_iff_of_ringEquiv`: the vanishing of Tor for modules that
  correspond to each other under an isomorphism of rings.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace RingTheory.TorIndependence

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [HasProjectiveResolutions C] [HasProjectiveResolutions D]

/-- Let `F` be an exact functor that preserves projective objects and commutes with the tensor
product with `M`.  Then `Torᵢ(F M, F N)` is `F` of `Torᵢ(M, N)`. -/
def torMapIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesProjectiveObjects] {M : C} (e : F ⋙ tensorLeft (F.obj M) ≅ tensorLeft M ⋙ F)
    (N : C) (i : ℕ) :
    ((Tor D i).obj (F.obj M)).obj (F.obj N) ≅ F.obj (((Tor C i).obj M).obj N) :=
  letI P := projectiveResolution N
  letI K := ((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  (F.mapProjectiveResolution P).isoLeftDerivedObj (tensorLeft (F.obj M)) i ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i).mapIso
      ((NatIso.mapHomologicalComplex e (ComplexShape.down ℕ)).app P.complex) ≪≫
    (K.sc i).mapHomologyIso F ≪≫ F.mapIso (P.isoLeftDerivedObj (tensorLeft M) i).symm

end

universe uR uT uA

variable {R : Type uR} [CommRing R] {T : Type uT} [CommRing T] (e : T ≃+* R)

/-- An `R`-module as a module over the isomorphic ring `T`, lifted to a larger universe. -/
def restrictUlift : ModuleCat.{uR} R ⥤ ModuleCat.{max uR uA} T :=
  ModuleCat.uliftFunctor.{uA} R ⋙ ModuleCat.restrictScalars e.toRingHom

instance : (restrictUlift.{uR, uT, uA} e).Additive := by unfold restrictUlift; infer_instance
instance : (restrictUlift.{uR, uT, uA} e).Full := by unfold restrictUlift; infer_instance
instance : (restrictUlift.{uR, uT, uA} e).Faithful := by unfold restrictUlift; infer_instance
instance : (restrictUlift.{uR, uT, uA} e).PreservesProjectiveObjects := by
  unfold restrictUlift; infer_instance
instance : PreservesFiniteLimits (restrictUlift.{uR, uT, uA} e) := by
  unfold restrictUlift; apply comp_preservesFiniteLimits
instance : PreservesFiniteColimits (restrictUlift.{uR, uT, uA} e) := by
  unfold restrictUlift; apply comp_preservesFiniteColimits

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The functor `restrictUlift` commutes with tensor products. -/
def restrictUliftTensorEquiv (M N : ModuleCat.{uR} R) :
    (restrictUlift.{uR, uT, uA} e).obj M ⊗[T] (restrictUlift.{uR, uT, uA} e).obj N ≃ₗ[T]
      (restrictUlift.{uR, uT, uA} e).obj (.of R (M ⊗[R] N)) :=
  letI f (X : ModuleCat.{uR} R) : (restrictUlift.{uR, uT, uA} e).obj X
      ≃ₛₗ[(e : T →+* R)] X :=
    { AddEquiv.ulift with map_smul' _ _ := rfl }
  letI t := TensorProduct.congr (f M) (f N)
  { t.toAddEquiv.trans AddEquiv.ulift.symm with
    map_smul' r x := congrArg ULift.up (t.map_smulₛₗ r x) }

variable {T : Type max uR uA} [CommRing T] (e : T ≃+* R)

/-- The functor `restrictUlift` commutes with the tensor product with `M`. -/
def restrictUliftTensorIso (M : ModuleCat.{uR} R) :
    restrictUlift.{uR, max uR uA, uA} e ⋙ tensorLeft ((restrictUlift.{uR, max uR uA, uA} e).obj M) ≅
      tensorLeft M ⋙ restrictUlift.{uR, max uR uA, uA} e :=
  NatIso.ofComponents (fun N ↦ (restrictUliftTensorEquiv e M N).toModuleIso) fun f ↦ by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl

/-- Let `e : T ≃+* R` be an isomorphism of rings, and let the `T`-modules `P` and `Q` correspond to
the `R`-modules `M` and `N`.  Then `Torᵢ(P, Q)` over `T` is zero if and only if `Torᵢ(M, N)` over
`R` is zero. -/
theorem isZero_tor_iff_of_ringEquiv {M N : ModuleCat.{uR} R} {P Q : ModuleCat.{max uR uA} T}
    (eM : P ≃+ M) (hM : ∀ (t : T) (x : P), eM (t • x) = e t • eM x)
    (eN : Q ≃+ N) (hN : ∀ (t : T) (x : Q), eN (t • x) = e t • eN x) (i : ℕ) :
    IsZero (((Tor (ModuleCat T) i).obj P).obj Q) ↔
      IsZero (((Tor (ModuleCat R) i).obj M).obj N) := by
  let F := restrictUlift.{uR, max uR uA, uA} e
  let g {X : ModuleCat.{max uR uA} T} {Y : ModuleCat.{uR} R} (h : X ≃+ Y)
      (hh : ∀ (t : T) (x : X), h (t • x) = e t • h x) : X ≅ F.obj Y :=
    LinearEquiv.toModuleIso
      ({ h.trans AddEquiv.ulift.symm with map_smul' t x := congrArg ULift.up (hh t x) } :
        X ≃ₗ[T] F.obj Y)
  rw [((((Tor (ModuleCat T) i).mapIso (g eM hM)).app Q) ≪≫
    ((Tor (ModuleCat T) i).obj _).mapIso (g eN hN) ≪≫
    torMapIso F (restrictUliftTensorIso e M) N i).isZero_iff]
  exact ⟨IsZero.of_full_of_faithful_of_isZero F _, F.map_isZero⟩

end RingTheory.TorIndependence
