/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.CommutativeAlgebra.Polynomial.Numerical
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# Twists of a sheaf by powers of invertible sheaves

For a sheaf of modules `ℱ` on a scheme, invertible sheaves `𝓛₁, …, 𝓛ᵣ` and integers `n₁, …, nᵣ`, the
twist is `ℱ ⊗ 𝓛₁^{⊗ n₁} ⊗ ⋯ ⊗ 𝓛ᵣ^{⊗ nᵣ}`. It is functorial for isomorphisms of `ℱ`, is `ℱ` for
exponents zero, and raising one exponent by one tensors it with the corresponding invertible sheaf.

## Main definitions

* `AlgebraicGeometry.twistedSheaf`: the twist `ℱ ⊗ 𝓛₁^{⊗ n₁} ⊗ ⋯ ⊗ 𝓛ᵣ^{⊗ nᵣ}`.
* `AlgebraicGeometry.twistList`: the twist by the invertible sheaves of a list of indices.
* `DCAG.SheafOfModules.Invertible.tensorProductSwapIso`: `(M ⊗ A) ⊗ B ≅ (M ⊗ B) ⊗ A`.
* `DCAG.SheafOfModules.Invertible.tensorProductPowerSuccIso`:
  `M ⊗ 𝓛^{⊗ (n + 1)} ≅ (M ⊗ 𝓛^{⊗ n}) ⊗ 𝓛`.
* `AlgebraicGeometry.twistedSheafIsoOfIso`: isomorphic sheaves have isomorphic twists.
* `AlgebraicGeometry.twistedSheafZeroIso`: the twist with exponents zero is the sheaf itself.
* `AlgebraicGeometry.twistedSheafUpdateIso`: the twist with the `i`-th exponent raised by one is the
  twist tensored with `𝓛ᵢ`.

## Main results

* `AlgebraicGeometry.twistedSheaf_induction`: a property kept by the tensor product with an
  invertible sheaf is kept by every twist.
* `AlgebraicGeometry.eulerCharacteristic_twistedSheaf_update`: the Euler characteristic of the twist
  with the `i`-th exponent raised by one is that of the twist tensored with `𝓛ᵢ`.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.SheafOfModules.TensorSheafification

universe v u w

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The tensor product of two sheaves of modules over `O`. -/
local macro:70 M:term:70 " ⊗ₛ " N:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj $M).obj $N)

/-- The isomorphism `(M ⊗ A) ⊗ B ≅ (M ⊗ B) ⊗ A`. -/
def tensorProductSwapIso
    (M A B : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (M ⊗ₛ A) ⊗ₛ B ≅ (M ⊗ₛ B) ⊗ₛ A :=
  tensorProductAssociator O hO M A B ≪≫
    tensorProductIso O hO (Iso.refl M) (tensorProductBraiding O hO A B) ≪≫
    (tensorProductAssociator O hO M B A).symm

/-- The isomorphism `M ⊗ L^{⊗ (n + 1)} ≅ (M ⊗ L^{⊗ n}) ⊗ L`. -/
def tensorProductPowerSuccIso
    (M L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [DCAG.SheafOfModules.IsInvertible O hO L] (n : ℤ) :
    M ⊗ₛ DCAG.SheafOfModules.TensorPower.tensorPower O hO L (n + 1) ≅
      (M ⊗ₛ DCAG.SheafOfModules.TensorPower.tensorPower O hO L n) ⊗ₛ L :=
  tensorProductIso O hO (Iso.refl M)
    (DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso O hO L n).symm ≪≫
    (tensorProductAssociator O hO M (DCAG.SheafOfModules.TensorPower.tensorPower O hO L n) L).symm

end DCAG.SheafOfModules.Invertible

namespace AlgebraicGeometry

open DCAG.SheafOfModules.Invertible

variable {X : Scheme.{u}} {r : ℕ}

/-- The tensor product of two sheaves of modules on `X`. -/
local macro:70 M:term:70 " ⊗ₛ " N:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
    X.presheaf (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj $M).obj $N)

/-- The twist `ℱ ⊗ 𝓛₁^{⊗ n₁} ⊗ ⋯ ⊗ 𝓛ᵣ^{⊗ nᵣ}` of a sheaf of modules `ℱ` by integer tensor powers of
invertible sheaves `𝓛₁, …, 𝓛ᵣ`, bracketed from the left. -/
def twistedSheaf (F : X.Modules) (L : Fin r → X.Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)] (n : Fin r → ℤ) :
    X.Modules :=
  (List.finRange r).foldl
    (fun M i ↦ M ⊗ₛ DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (L i)
      (n i)) F

section TwistList

variable (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The twist `M ⊗ 𝓛ᵢ^{⊗ eᵢ} ⊗ 𝓛ⱼ^{⊗ eⱼ} ⊗ ⋯` of a sheaf of modules `M` along a list `i, j, …` of
indices, bracketed from the left. -/
def twistList (e : Fin r → ℤ) (l : List (Fin r)) (M : X.Modules) : X.Modules :=
  l.foldl (fun M i ↦ M ⊗ₛ DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
    (L i) (e i)) M

/-- Isomorphic sheaves have isomorphic twists along a list. -/
def twistListIso (e : Fin r → ℤ) (l : List (Fin r)) :
    ∀ {M M' : X.Modules}, (M ≅ M') → (twistList L e l M ≅ twistList L e l M') := by
  induction l with
  | nil => exact fun ε ↦ ε
  | cons i t ih => exact fun ε ↦ ih (tensorProductIso X.presheaf X.ringCatSheaf.2 ε (Iso.refl _))

/-- Exponents that agree on the indices of a list give isomorphic twists along the list. -/
def twistListCongrIso {e₁ e₂ : Fin r → ℤ} (l : List (Fin r))
    (h : ∀ i ∈ l, e₁ i = e₂ i) : ∀ M : X.Modules, twistList L e₁ l M ≅ twistList L e₂ l M := by
  induction l with
  | nil => exact fun _ ↦ Iso.refl _
  | cons i t ih =>
    exact fun M ↦
      twistListIso L e₁ t (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl M)
          (DCAG.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf X.ringCatSheaf.2 (L i)
            (h i (List.mem_cons_self ..)))) ≪≫
        ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) _

/-- The twist of `M ⊗ A` along a list is the twist of `M` tensored with `A`. -/
def twistListTensorIso (e : Fin r → ℤ) (l : List (Fin r)) :
    ∀ M A : X.Modules, twistList L e l (M ⊗ₛ A) ≅ twistList L e l M ⊗ₛ A := by
  induction l with
  | nil => exact fun _ _ ↦ Iso.refl _
  | cons i t ih =>
    exact fun M A ↦ twistListIso L e t (tensorProductSwapIso _ _ M A _) ≪≫ ih _ A

/-- The twist along a list with exponents zero is the sheaf itself. -/
def twistListZeroIso (l : List (Fin r)) :
    ∀ M : X.Modules, twistList L 0 l M ≅ M := by
  induction l with
  | nil => exact fun _ ↦ Iso.refl _
  | cons i t ih =>
    exact fun M ↦ ih _ ≪≫ tensorProductRightUnitor X.presheaf X.ringCatSheaf.2 M

/-- Let `l` be a list of indices without repetitions that contains `i`, and let `e₁` and `e₂` be
exponents that agree on `l` away from `i`, with `e₁ᵢ = e₂ᵢ + 1`. Then the twist along `l` with
exponents `e₁` is the twist with exponents `e₂` tensored with `𝓛ᵢ`. -/
def twistListUpdateIso {e₁ e₂ : Fin r → ℤ} (i : Fin r) (hi : e₁ i = e₂ i + 1) :
    ∀ l : List (Fin r), l.Nodup → i ∈ l → (∀ j ∈ l, j ≠ i → e₁ j = e₂ j) →
      ∀ M : X.Modules, twistList L e₁ l M ≅ twistList L e₂ l M ⊗ₛ L i := by
  intro l
  induction l with
  | nil => exact fun _ h ↦ absurd h (by simp)
  | cons a t ih =>
    intro hnd hmem hagree M
    by_cases ha : a = i
    · subst ha
      exact twistListCongrIso L t (fun j hj ↦ hagree j (List.mem_cons_of_mem _ hj)
            fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ hj)) _ ≪≫
          twistListIso L e₂ t
            (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl M)
                (DCAG.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf X.ringCatSheaf.2
                  (L a) hi) ≪≫
              tensorProductPowerSuccIso X.presheaf X.ringCatSheaf.2 M (L a) (e₂ a)) ≪≫
        twistListTensorIso L e₂ t _ (L a)
    · exact ih (List.nodup_cons.1 hnd).2 ((List.mem_cons.1 hmem).resolve_left (Ne.symm ha))
          (fun j hj ↦ hagree j (List.mem_cons_of_mem _ hj)) _ ≪≫
        tensorProductIso X.presheaf X.ringCatSheaf.2
          (twistListIso L e₂ t
            (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl M)
              (DCAG.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf X.ringCatSheaf.2 (L a)
                (hagree a (List.mem_cons_self ..) ha))))
          (Iso.refl (L i))

end TwistList

section Twists

variable (F : X.Modules) (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- Isomorphic sheaves have isomorphic twists. -/
def twistedSheafIsoOfIso {F F' : X.Modules} (ε : F ≅ F') (n : Fin r → ℤ) :
    twistedSheaf F L n ≅ twistedSheaf F' L n :=
  twistListIso L n (List.finRange r) ε

/-- The twist with all exponents zero is the sheaf itself. -/
def twistedSheafZeroIso : twistedSheaf F L 0 ≅ F :=
  twistListZeroIso L (List.finRange r) F

/-- The twist with the `i`-th exponent raised by one is the twist tensored with `𝓛ᵢ`. -/
def twistedSheafUpdateIso (n : Fin r → ℤ) (i : Fin r) :
    twistedSheaf F L (Function.update n i (n i + 1)) ≅ twistedSheaf F L n ⊗ₛ L i :=
  twistListUpdateIso L i (Function.update_self ..) (List.finRange r) (List.nodup_finRange r)
    (List.mem_finRange i) (fun _ _ hj ↦ Function.update_of_ne hj _ _) F

/-- A property of sheaves of modules that is kept by the tensor product with an invertible sheaf is
kept by every twist. -/
theorem twistedSheaf_induction {P : X.Modules → Prop}
    (h : ∀ M N : X.Modules, P M → DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N →
      P (M ⊗ₛ N)) (hF : P F) (n : Fin r → ℤ) : P (twistedSheaf F L n) := by
  have key : ∀ (l : List (Fin r)) (M : X.Modules), P M → P (twistList L n l M) := by
    intro l
    induction l with
    | nil => exact fun _ hM ↦ hM
    | cons i t ih =>
      exact fun M hM ↦
        ih _ (h M _ hM (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf
          X.ringCatSheaf.2 (L i) (n i)))
  exact key (List.finRange r) F hF

end Twists

section EulerCharacteristic

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) (F : X.Modules) (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The Euler characteristic of the twist with the `i`-th exponent raised by one is that of the
twist tensored with `𝓛ᵢ`. -/
theorem eulerCharacteristic_twistedSheaf_update [IsProper f] (n : Fin r → ℤ) (i : Fin r)
    (h₁ : (twistedSheaf F L (Function.update n i (n i + 1))).IsCoherent)
    (h₂ : SheafOfModules.IsCoherent (R := X.ringCatSheaf) (twistedSheaf F L n ⊗ₛ L i)) :
    eulerCharacteristic k f (twistedSheaf F L (Function.update n i (n i + 1))) =
      eulerCharacteristic k f (twistedSheaf F L n ⊗ₛ L i) :=
  eulerCharacteristic_eq_of_iso k f (twistedSheafUpdateIso F L n i)

end EulerCharacteristic

end AlgebraicGeometry

end
