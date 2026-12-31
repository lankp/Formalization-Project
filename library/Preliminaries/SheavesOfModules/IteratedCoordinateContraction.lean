/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/IteratedCoordinateContraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ContractionDeterminant
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower
public import Preliminaries.SheavesOfModules.CoordinateContractionStalk

/-!
# Iterated contractions of the Koszul complex on stalks

## Main definitions

* `Koszul.tupleD`: the composition `⋀^n E → ⋀^0 E` of the contractions by the linear forms `f 0`, …,
  `f (n - 1)`, in this order.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.tupleCoordKoszulD`: the composition `⋀^i F ⟶ ⋀^0
  F` of the contractions by the coordinates `f 0`, …, `f (i - 1)`, in this order.
* `DCAG.RegularSequence.KoszulChainData.tupleCoordKoszulD`: the composition `⋀^i F ⟶ ⋀^0 F` of the
  contractions by the coordinates `f 0`, …, `f (i - 1)`, in this order.
* `DCAG.RegularSequence.KoszulChainData.tupleCoordKoszulDOf`: the composition `K_p ⟶ K_q` of `i`
  contractions by coordinates, for `q + i = p`.

## Main results

* `Koszul.listContractionDual_eq_tupleD`: the composition of the contractions by `f` is the pairing
  with `f`. *
  `TensorExteriorSymmetricAlgebras.exteriorKoszulStalkEquiv_stalkLin_tupleCoordKoszulD`:
  on stalks, the composition of the contractions by coordinates is that of the contractions of the
  free module.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.listContractionDual_exteriorKoszulStalkEquiv`: on
  stalks, the composition of the contractions by coordinates is the pairing with the coordinates.

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite TopologicalSpace
open scoped ExteriorAlgebra

namespace Koszul

/-! ### The iterate of the ring-level contractions -/

section Tuple

universe t s

variable {R : Type t} [CommRing R] {E : Type s} [AddCommGroup E] [Module R E]

/-- The composition `⋀^n E → ⋀^0 E` of the contractions by the linear forms `f 0`, …, `f (n - 1)`,
in this order. -/
def tupleD : (n : ℕ) → (Fin n → Module.Dual R E) → ((⋀[R]^n E) →ₗ[R] ⋀[R]^0 E)
  | 0 => fun _ ↦ LinearMap.id
  | n + 1 => fun f ↦ (tupleD n fun k ↦ f k.succ).comp (Koszul.d (f 0) n)

/-- The composition of no contraction is the identity. -/
@[simp]
theorem tupleD_zero (f : Fin 0 → Module.Dual R E) :
    tupleD 0 f = (LinearMap.id : (⋀[R]^0 E) →ₗ[R] ⋀[R]^0 E) := rfl

/-- The composition `tupleD (n + 1) f` begins with the contraction by `f 0`. -/
@[simp]
theorem tupleD_succ (n : ℕ) (f : Fin (n + 1) → Module.Dual R E) :
    tupleD (n + 1) f = (tupleD n fun k ↦ f k.succ).comp (Koszul.d (f 0) n) := rfl

/-- The composition `tupleD (n + 1) f` on an element. -/
theorem tupleD_succ_apply (n : ℕ) (f : Fin (n + 1) → Module.Dual R E) (y : ⋀[R]^(n + 1) E) :
    tupleD (n + 1) f y = tupleD n (fun k ↦ f k.succ) (Koszul.d (f 0) n y) := rfl

/-- The composition of the contractions by `f` is the pairing with `f`. -/
theorem listContractionDual_eq_tupleD (n : ℕ) (f : Fin n → Module.Dual R E) (y : ⋀[R]^n E) :
    listContractionDual n (List.ofFn f) y =
      ExteriorAlgebra.algebraMapInv ((tupleD n f y : ⋀[R]^0 E) : ExteriorAlgebra R E) := by
  induction n with
  | zero => rw [List.ofFn_zero, listContractionDual_apply, listContraction_nil]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, listContractionDual_apply, listContraction_cons_apply,
      tupleD_succ_apply, ← ih (fun k ↦ f k.succ) (Koszul.d (f 0) n y),
      listContractionDual_apply, d_apply_coe]

end Tuple

end Koszul

namespace DCAG.RegularSequence

/-! ### Functoriality of the map induced on stalks -/

section Stalks

universe u

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  {M N P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}

/-- The identity is the identity on stalks. -/
theorem stalkLin_id (x : ↥X) (m : ↑(TopCat.Presheaf.stalk M.presheaf x)) :
    stalkLin (𝟙 M) x m = m := by
  obtain ⟨U, hx, s, rfl⟩ := exists_germAddHom_eq M m
  exact stalkLin_germAddHom (𝟙 M) U hx s

/-- A composition is the composition on stalks. -/
theorem stalkLin_comp (ψ : M ⟶ N) (χ : N ⟶ P) (x : ↥X)
    (m : ↑(TopCat.Presheaf.stalk M.presheaf x)) :
    stalkLin (ψ ≫ χ) x m = stalkLin χ x (stalkLin ψ x m) := by
  obtain ⟨U, hx, s, rfl⟩ := exists_germAddHom_eq M m
  rw [stalkLin_germAddHom, stalkLin_germAddHom, stalkLin_germAddHom,
    PresheafOfModules.comp_app, CategoryTheory.comp_apply]

end Stalks

end DCAG.RegularSequence

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

/-! ### The iterated coordinate contraction on the exterior powers -/

section Tuple

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  (A : TensorExteriorSymmetricAlgebras J (SheafOfModules.free (R := toRingCat J Osharp) ι))

/-- The composition `⋀^i F ⟶ ⋀^0 F` of the contractions by the coordinates `f 0`, …, `f (i - 1)`, in
this order. -/
def tupleCoordKoszulD : (i : ℕ) → (Fin i → ι) → (A.exteriorPower i ⟶ A.exteriorPower 0)
  | 0 => fun _ ↦ 𝟙 (A.exteriorPower 0)
  | i + 1 => fun f ↦ A.coordKoszulDNat (f 0) i ≫ tupleCoordKoszulD i fun k ↦ f k.succ

/-- The composition of no contraction is the identity. -/
@[simp]
theorem tupleCoordKoszulD_zero (f : Fin 0 → ι) :
    A.tupleCoordKoszulD 0 f = 𝟙 (A.exteriorPower 0) := rfl

/-- The composition `tupleCoordKoszulD (i + 1) f` begins with the contraction by the coordinate `f
0`. -/
@[simp]
theorem tupleCoordKoszulD_succ (i : ℕ) (f : Fin (i + 1) → ι) :
    A.tupleCoordKoszulD (i + 1) f =
      A.coordKoszulDNat (f 0) i ≫ A.tupleCoordKoszulD i fun k ↦ f k.succ := rfl

end Tuple

/-! ### The iterated coordinate contraction at a stalk -/

section Stalk

universe u

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  (A : TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (DCAG.RegularSequence.koszulFreeSheaf Osharp r))

/-- On stalks, the composition of the contractions by coordinates is that of the contractions of the
free module. -/
theorem exteriorKoszulStalkEquiv_stalkLin_tupleCoordKoszulD (i : ℕ) (f : Fin i → Fin r)
    (x : ↥X) (m : ↑(TopCat.Presheaf.stalk (A.exteriorPower i).val.presheaf x)) :
    DCAG.SheafOfModules.exteriorKoszulStalkEquiv A 0 x
        (DCAG.RegularSequence.stalkLin
          (A.tupleCoordKoszulD i fun k ↦ ULift.up (f k)).val x m) =
      Koszul.tupleD i
        (fun k ↦ (LinearMap.proj (f k) :
          Module.Dual ↑(TopCat.Presheaf.stalk Osharp.obj x)
            (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x))))
        (DCAG.SheafOfModules.exteriorKoszulStalkEquiv A i x m) := by
  induction i with
  | zero =>
    rw [A.tupleCoordKoszulD_zero, SheafOfModules.id_val,
      DCAG.RegularSequence.stalkLin_id, Koszul.tupleD_zero, LinearMap.id_apply]
  | succ i ih =>
    have hone := A.exteriorKoszulStalkEquiv_stalkLin_coordKoszulD (f 0) i x m
    refine Eq.trans (congrArg
      (fun φ : A.exteriorPower (i + 1) ⟶ A.exteriorPower 0 ↦
        DCAG.SheafOfModules.exteriorKoszulStalkEquiv A 0 x
          (DCAG.RegularSequence.stalkLin (SheafOfModules.Hom.val φ) x m))
      (A.tupleCoordKoszulD_succ i fun k ↦ ULift.up (f k))) ?_
    refine Eq.trans (congrArg
      (fun z ↦ DCAG.SheafOfModules.exteriorKoszulStalkEquiv A 0 x z)
      (DCAG.RegularSequence.stalkLin_comp
        (A.coordKoszulDNat (ULift.up (f 0)) i).val
        (A.tupleCoordKoszulD i fun k ↦ ULift.up (f k.succ)).val x m)) ?_
    refine Eq.trans (ih (fun k ↦ f k.succ)
      (DCAG.RegularSequence.stalkLin
        (A.coordKoszulDNat (ULift.up (f 0)) i).val x m)) ?_
    exact congrArg
      (fun z : ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^i
          (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x)) =>
        Koszul.tupleD i
          (fun k ↦ (LinearMap.proj (f k.succ) :
            Module.Dual ↑(TopCat.Presheaf.stalk Osharp.obj x)
              (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x)))) z)
      hone

/-- On stalks, the composition of the contractions by coordinates is the pairing with the
coordinates. -/
theorem listContractionDual_exteriorKoszulStalkEquiv (i : ℕ) (f : Fin i → Fin r) (x : ↥X)
    (m : ↑(TopCat.Presheaf.stalk (A.exteriorPower i).val.presheaf x)) :
    Koszul.listContractionDual i
        (List.ofFn fun k ↦ (LinearMap.proj (f k) :
          Module.Dual ↑(TopCat.Presheaf.stalk Osharp.obj x)
            (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x))))
        (DCAG.SheafOfModules.exteriorKoszulStalkEquiv A i x m) =
      ExteriorAlgebra.algebraMapInv
        ((DCAG.SheafOfModules.exteriorKoszulStalkEquiv A 0 x
            (DCAG.RegularSequence.stalkLin
              (A.tupleCoordKoszulD i fun k ↦ ULift.up (f k)).val x m) :
          ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^0
            (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x))) :
          ExteriorAlgebra ↑(TopCat.Presheaf.stalk Osharp.obj x)
            (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x))) := by
  rw [Koszul.listContractionDual_eq_tupleD,
    A.exteriorKoszulStalkEquiv_stalkLin_tupleCoordKoszulD i f x m]

end Stalk

end SheafOfModules.TensorExteriorSymmetricAlgebras

namespace DCAG.RegularSequence.KoszulChainData

/-! ### The iterated coordinate contraction on the terms of the Koszul chain complex -/

section Chain

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J
    (SheafOfModules.free (R := toRingCat J Osharp) ι)}
  {g : SheafOfModules.free (R := toRingCat J Osharp) ι ⟶
    SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A g)

/-- The contraction `K_{n+1} ⟶ K_n` of the Koszul complex by a coordinate. -/
def coordKoszulDNat (j : ι) (n : ℕ) :
    K.chain.X ((n + 1 : ℕ) : ℤ) ⟶ K.chain.X ((n : ℕ) : ℤ) :=
  K.coordKoszulD j (show ((n : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-- **The `i`-fold composite of coordinate contractions on the terms of the Koszul chain
complex**, `K_i ⟶ K_0`, contracting by the first entry of the tuple first. -/
def tupleCoordKoszulD :
    (i : ℕ) → (Fin i → ι) → (K.chain.X ((i : ℕ) : ℤ) ⟶ K.chain.X ((0 : ℕ) : ℤ))
  | 0 => fun _ ↦ 𝟙 (K.chain.X ((0 : ℕ) : ℤ))
  | i + 1 => fun f ↦ K.coordKoszulDNat (f 0) i ≫ tupleCoordKoszulD i fun k ↦ f k.succ

/-- The composite of coordinate contractions by the empty tuple is the identity of `K_0`. -/
@[simp]
theorem tupleCoordKoszulD_zero (f : Fin 0 → ι) :
    K.tupleCoordKoszulD 0 f = 𝟙 (K.chain.X ((0 : ℕ) : ℤ)) := rfl

/-- The composite of coordinate contractions by a tuple of length `i + 1` on the terms of the
Koszul chain complex is `δ_{f 0} : K_{i+1} ⟶ K_i` followed by the composite of the contractions by
the remaining entries. -/
@[simp]
theorem tupleCoordKoszulD_succ (i : ℕ) (f : Fin (i + 1) → ι) :
    K.tupleCoordKoszulD (i + 1) f =
      K.coordKoszulDNat (f 0) i ≫ K.tupleCoordKoszulD i fun k ↦ f k.succ := rfl

/-- The composition `K_p ⟶ K_q` of `i` contractions by coordinates, for `q + i = p`. -/
def tupleCoordKoszulDOf :
    (i : ℕ) → (Fin i → ι) → ∀ {p q : ℤ}, q + (i : ℤ) = p → (K.chain.X p ⟶ K.chain.X q)
  | 0 => fun _ {p q} h ↦ eqToHom (congrArg K.chain.X (show p = q by push_cast at h; lia))
  | i + 1 => fun f {p q} h ↦
      K.coordKoszulD (f 0) (show p - 1 + 1 = p by ring) ≫
        tupleCoordKoszulDOf i (fun k ↦ f k.succ)
          (show q + (i : ℤ) = p - 1 by push_cast at h ⊢; lia)

/-- The composition of no contraction is the identity `K_p = K_q`. -/
@[simp]
theorem tupleCoordKoszulDOf_zero (f : Fin 0 → ι) {p q : ℤ} (h : q + ((0 : ℕ) : ℤ) = p) :
    K.tupleCoordKoszulDOf 0 f h =
      eqToHom (congrArg K.chain.X (show p = q by push_cast at h; lia)) := rfl

/-- The composition `tupleCoordKoszulDOf (i + 1) f` begins with the contraction by the coordinate `f
0`. -/
@[simp]
theorem tupleCoordKoszulDOf_succ (i : ℕ) (f : Fin (i + 1) → ι) {p q : ℤ}
    (h : q + ((i + 1 : ℕ) : ℤ) = p) :
    K.tupleCoordKoszulDOf (i + 1) f h =
      K.coordKoszulD (f 0) (show p - 1 + 1 = p by ring) ≫
        K.tupleCoordKoszulDOf i (fun k ↦ f k.succ)
          (show q + (i : ℤ) = p - 1 by push_cast at h ⊢; lia) := rfl

/-- The contraction `K_{n+1} ⟶ K_n` is that of the exterior powers. -/
theorem coordKoszulDNat_eq (j : ι) (n : ℕ) :
    K.coordKoszulDNat j n =
      (K.chainXIso ((n + 1 : ℕ) : ℤ)).inv ≫ A.coordKoszulDNat j n ≫
        (K.chainXIso ((n : ℕ) : ℤ)).hom := rfl

/-- The composition of contractions of the Koszul complex is that of the exterior powers. -/
theorem tupleCoordKoszulD_eq (i : ℕ) (f : Fin i → ι) :
    K.tupleCoordKoszulD i f =
      (K.chainXIso ((i : ℕ) : ℤ)).inv ≫ A.tupleCoordKoszulD i f ≫
        (K.chainXIso ((0 : ℕ) : ℤ)).hom := by
  induction i with
  | zero =>
    rw [K.tupleCoordKoszulD_zero,
      SheafOfModules.TensorExteriorSymmetricAlgebras.tupleCoordKoszulD_zero,
      Category.id_comp, Iso.inv_hom_id]
  | succ i ih =>
    rw [K.tupleCoordKoszulD_succ, K.coordKoszulDNat_eq, ih (fun k ↦ f k.succ),
      DCAG.iso_conj_comp,
      SheafOfModules.TensorExteriorSymmetricAlgebras.tupleCoordKoszulD_succ]

end Chain

end DCAG.RegularSequence.KoszulChainData

end
