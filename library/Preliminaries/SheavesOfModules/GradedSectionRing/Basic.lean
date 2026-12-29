/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Divisors.TensorPower

/-!
# The graded ring of sections of an invertible sheaf

Let `L` be an invertible sheaf of modules on a ringed site. Tag 01CV defines the *associated
graded ring*

  `Γ_*(X, L) = ⨁_{n ≥ 0} Γ(X, L^{⊗ n})`,

whose multiplication sends `s ∈ Γ(X, L^{⊗ a})` and `t ∈ Γ(X, L^{⊗ b})` to the section of
`L^{⊗ (a + b)}` corresponding to `s ⊗ t` under the multiplication isomorphism
`L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}` of Tag 01CU. This file builds that multiplication and the
part of its ring axioms which is a formal consequence of the monoidal structure: associativity
and the two unit laws; commutativity and additivity are proved in sibling files (see the
implementation notes).

The construction is done twice. First abstractly: in any monoidal category `C` the global
sections of an object `M` are the morphisms `𝟙_ C ⟶ M`, and `Hom(𝟙_ C, -)` carries a
multiplication `Γ(M) × Γ(N) → Γ(M ⊗ N)`, namely `s ⊗ₘ t` precomposed with the inverse of the
left unitor of the unit. A `DCAG.Monoidal.PowerSystem` is then a family `obj : ℕ → C` of
candidate tensor powers of an object, with `obj 0 ≅ 𝟙_ C` and with successor comparisons
`obj n ⊗ gen ≅ obj (n + 1)`; from these the multiplication isomorphisms `μ_{a,b}` are built by
induction on `b`, they are proved associative, and the multiplication of sections inherits
associativity and the unit laws. Second concretely: the integer tensor powers of Tag 01CU, for
non-negative exponents, form such a power system, and the sheaf-level multiplication of global
sections is read off it.

## Main definitions

* `DCAG.Monoidal.sectionTensor`: the product `Γ(M) × Γ(N) → Γ(M ⊗ N)` of global sections in
  a monoidal category.
* `DCAG.Monoidal.PowerSystem`: a family of candidate tensor powers of an object, with the
  identification of the zeroth power with the tensor unit and the successor comparisons.
* `DCAG.Monoidal.PowerSystem.mulIso`: the multiplication isomorphism
  `obj a ⊗ obj b ≅ obj (a + b)`.
* `DCAG.Monoidal.PowerSystem.sectionMul` and `sectionOne`: the graded multiplication of
  global sections, and the unit in degree zero.
* `DCAG.SheafOfModules.Invertible.tensorPowerSystem`: the non-negative tensor powers of an
  invertible sheaf of modules, as a power system.
* `DCAG.SheafOfModules.Invertible.tensorPowerMulIso`: the multiplication isomorphism
  `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}`, and `tensorSheafPowerMulIso` for the same written with
  the tensor product sheaf of Tag 05NA.
* `DCAG.SheafOfModules.Invertible.sectionMul`, `sectionOne` and `sectionPow`: the
  multiplication `Γ(X, L^{⊗ a}) × Γ(X, L^{⊗ b}) → Γ(X, L^{⊗ (a + b)})` on the sections of
  Mathlib's `SheafOfModules.sections`, the unit section, and powers of a single section.
* `DCAG.SheafOfModules.Invertible.sectionsCongr`: transport of a global section along an
  equality of exponents, which is what the statements of associativity and of the left unit
  law need.

## Main results

* `DCAG.Monoidal.PowerSystem.mulIso_assoc`: **the multiplication isomorphisms of a power
  system are associative.** This is the associativity constraint of Tag 01CU; it is a formal
  consequence of the pentagon and the naturality of the structural isomorphisms.
* `DCAG.SheafOfModules.Invertible.tensorPowerMulIso_assoc`: associativity of the
  multiplication isomorphisms of the tensor powers of an invertible sheaf of modules.

## Implementation notes

The two remaining ring axioms are proved in sibling files.

1. *Commutativity.* `s * t` and `t * s` differ by the scalar comparing `μ_{a,b}` with
   `β ≫ μ_{b,a}`, which is the commutativity constraint whose formulation Tag 01CU omits. It
   is **not** a formal consequence of the symmetric monoidal axioms: in a general symmetric
   monoidal category an invertible object only satisfies `β ≫ β = 𝟙`, and the odd line in
   super vector spaces has `β = -𝟙`. `sectionMul_comm` is therefore stated with the constraint
   as an explicit hypothesis. For the tensor powers of an invertible sheaf the constraint is
   `DCAG.SheafOfModules.Invertible.tensorPowerMulIso_comm` in `Commutativity.lean`.
2. *Additivity.* Passing from the graded *monoid* to a graded *ring* on
   `⨁_n Γ(X, L^{⊗ n})` — a `DirectSum.GSemiring`, i.e. the distributive laws — needs the
   multiplication to be biadditive, which is `CategoryTheory.MonoidalPreadditive` for the
   tensor product of sheaves of modules, `DCAG.SheafOfModules.monoidalPreadditive`. The
   graded ring is `DCAG.Monoidal.PowerSystem.gradedRing` and
   `DCAG.SheafOfModules.Invertible.homGradedRing`.

Everything in *this file* is independent of both, so the multiplication, its associativity, its
unit laws and the resulting `GradedMonoid.GMonoid` structure are unconditional and need no
preadditivity; the graded ring is assembled in `Ring.lean` and made commutative in
`Commutativity.lean`, where `DCAG.SheafOfModules.Invertible.homGradedCommRingOfInvertible`
carries `@[stacks 01CV "associated graded ring"]`.

The grading is by `ℕ`, as in Tag 01CV (`⨁_{n ≥ 0}`), and this is also what makes the
construction cheap: in `ℕ` the identities `a + 0 = a` and `a + (b + 1) = (a + b) + 1` hold by
`rfl`, so the recursion defining `mulIso` and the statement of the unit law in degree
`(a, 0)` need no transport along an equality of exponents. The `ℤ`-graded module
`Γ_*(X, L, F)` of Tag 01CV is not built here; the same recursion gives the multiplication
`Γ(L^{⊗ a}) × Γ(L^{⊗ b}) → Γ(L^{⊗ (a + b)})` for `a : ℤ` and `b : ℕ`, at the cost of a
`tensorPowerReindex` at every step.

The tensor powers are `DCAG.SheafOfModules.Invertible.tensorPower`, keyed on
`AlgebraicGeometry.SheafOfModules.IsInvertible`, and the monoidal structure on sheaves of
modules is `DCAG.SheafOfModules.monoidalCategory`, activated here as a local instance as
that file prescribes. The two are related by `DCAG.SheafOfModules.tensorObjIso`, which
identifies the monoidal tensor product with the tensor product sheaf
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf` that the successor comparison
`tensorPowerSuccIso` is stated for.

`tensorPowerSystem` is marked `@[implicit_reducible]`: the generic lemmas about a power system
speak of `(tensorPowerSystem O hO L).obj n` while the sheaf-level statements speak of
`tensorPower O hO L (n : ℤ)`, and without reducibility `rw` rejects every goal mixing the two
with "target expression is not type-correct under the `implicit` transparency level".

The multiplicativity of nonvanishing loci, `X_{s t} = X_s ∩ X_t`, is not here: it is a
statement about germs, not about the monoidal structure, and it needs the local description of
the tensor product of invertible sheaves.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Multiplication of global sections in a monoidal category -/

/-- The product of two global sections: the tensor product of the two morphisms out of the
tensor unit, precomposed with the inverse of the left unitor of the unit. -/
def sectionTensor {M N : C} (s : 𝟙_ C ⟶ M) (t : 𝟙_ C ⟶ N) : 𝟙_ C ⟶ M ⊗ N :=
  (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)

/-- Postcomposing a product of global sections with a tensor product of morphisms is the product
of the postcomposed sections. -/
@[reassoc (attr := simp)]
theorem sectionTensor_comp_tensorHom {M N M' N' : C} (s : 𝟙_ C ⟶ M) (t : 𝟙_ C ⟶ N)
    (f : M ⟶ M') (g : N ⟶ N') :
    sectionTensor s t ≫ (f ⊗ₘ g) = sectionTensor (s ≫ f) (t ≫ g) := by
  simp [sectionTensor]

/-! ### Coherence lemmas for the multiplication of tensor powers -/

/-- The degree-zero case of associativity of the multiplication of tensor powers, isolated
from the indices. -/
theorem mulIso_assoc_aux_zero {A B D E : C} (f : A ⊗ B ⟶ D) (e : E ≅ 𝟙_ C) :
    (f ▷ E) ≫ (D ◁ e.hom) ≫ (ρ_ D).hom
      = (α_ A B E).hom ≫ (A ◁ ((B ◁ e.hom) ≫ (ρ_ B).hom)) ≫ f := by
  rw [← whisker_exchange_assoc, rightUnitor_naturality]
  simp

/-- The inductive step of associativity of the multiplication of tensor powers, isolated from
the indices: only the naturality of the structural isomorphisms and the pentagon are used. -/
theorem mulIso_assoc_aux_succ {A B D E G F Pc Pc1 E1 F1 G1 Lg : C}
    (f : A ⊗ B ⟶ D) (g : D ⊗ Pc ⟶ E) (h : B ⊗ Pc ⟶ F) (k : A ⊗ F ⟶ G)
    {q : G ⟶ E} {q1 : G1 ⟶ E1}
    (σc : Pc ⊗ Lg ≅ Pc1) (σE : E ⊗ Lg ≅ E1) (σF : F ⊗ Lg ≅ F1) (σG : G ⊗ Lg ≅ G1)
    (hq : (q ▷ Lg) ≫ σE.hom = σG.hom ≫ q1)
    (ih : (f ▷ Pc) ≫ g = (α_ A B Pc).hom ≫ (A ◁ h) ≫ k ≫ q) :
    (f ▷ Pc1) ≫ ((D ◁ σc.inv) ≫ (α_ D Pc Lg).inv ≫ (g ▷ Lg) ≫ σE.hom)
      = (α_ A B Pc1).hom ≫
          (A ◁ ((B ◁ σc.inv) ≫ (α_ B Pc Lg).inv ≫ (h ▷ Lg) ≫ σF.hom)) ≫
          ((A ◁ σF.inv) ≫ (α_ A F Lg).inv ≫ (k ▷ Lg) ≫ σG.hom) ≫ q1 := by
  have hcoh : (α_ (A ⊗ B) Pc Lg).inv ≫ (α_ A B Pc).hom ▷ Lg
      = (α_ A B (Pc ⊗ Lg)).hom ≫ A ◁ (α_ B Pc Lg).inv ≫ (α_ A (B ⊗ Pc) Lg).inv := by
    monoidal_coherence
  simp only [Category.assoc]
  rw [← hq]
  simp only [whiskerLeft_comp, Category.assoc]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ih]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← associator_naturality_right_assoc,
    reassoc_of% hcoh]

/-! ### Systems of tensor powers -/

/-- A *power system* in a monoidal category: an object `gen`, a family `obj n` of candidate
`n`-th tensor powers of it, the identification of the zeroth with the tensor unit, and the
successor comparisons `obj n ⊗ gen ≅ obj (n + 1)`. -/
structure PowerSystem (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The object whose tensor powers are being described. -/
  gen : C
  /-- The `n`-th tensor power. -/
  obj : ℕ → C
  /-- The zeroth tensor power is the tensor unit. -/
  objZeroIso : obj 0 ≅ 𝟙_ C
  /-- One more tensor factor. -/
  succIso : ∀ n, obj n ⊗ gen ≅ obj (n + 1)

namespace PowerSystem

variable (S : PowerSystem C)

/-- The multiplication isomorphism `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}`, by induction on `b`:
the right unitor in degree `(a, 0)`, and otherwise one more tensor factor split off by the
successor comparison and reassociated. -/
noncomputable def mulIso (a : ℕ) : (b : ℕ) → S.obj a ⊗ S.obj b ≅ S.obj (a + b)
  | 0 => whiskerLeftIso _ S.objZeroIso ≪≫ ρ_ _
  | b + 1 => whiskerLeftIso _ (S.succIso b).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (mulIso a b) S.gen ≪≫ S.succIso (a + b)

/-- In degree `(a, 0)` the multiplication isomorphism is the right unitor, after identifying
the zeroth power with the tensor unit. -/
theorem mulIso_zero (a : ℕ) :
    S.mulIso a 0 = whiskerLeftIso _ S.objZeroIso ≪≫ ρ_ _ := rfl

/-- In degree `(a, b + 1)` the multiplication isomorphism splits off one tensor factor by the
successor comparison, reassociates, and applies the multiplication isomorphism in degree
`(a, b)`. -/
theorem mulIso_succ (a b : ℕ) :
    S.mulIso a (b + 1) = whiskerLeftIso _ (S.succIso b).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (S.mulIso a b) S.gen ≪≫ S.succIso (a + b) := rfl

/-- Transport along an equality of exponents commutes with the successor comparison. -/
theorem eqToHom_whiskerRight_succIso {m n : ℕ} (e : m = n) :
    (eqToHom (congrArg S.obj e) ▷ S.gen) ≫ (S.succIso n).hom
      = (S.succIso m).hom ≫ eqToHom (congrArg S.obj (congrArg (· + 1) e)) := by
  subst e; simp

/-- **The multiplication isomorphisms of a power system are associative**: this is the
associativity constraint of Tag 01CU, for non-negative exponents. -/
theorem mulIso_assoc (a b : ℕ) : ∀ (c : ℕ),
    ((S.mulIso a b).hom ▷ S.obj c) ≫ (S.mulIso (a + b) c).hom
      = (α_ _ _ _).hom ≫ (S.obj a ◁ (S.mulIso b c).hom) ≫ (S.mulIso a (b + c)).hom
          ≫ eqToHom (congrArg S.obj (Nat.add_assoc a b c).symm)
  | 0 => by
      simp only [mulIso_zero, Iso.trans_hom, whiskerLeftIso_hom, eqToHom_refl, Category.comp_id]
      exact mulIso_assoc_aux_zero (S.mulIso a b).hom S.objZeroIso
  | c + 1 =>
      mulIso_assoc_aux_succ (S.mulIso a b).hom (S.mulIso (a + b) c).hom (S.mulIso b c).hom
        (S.mulIso a (b + c)).hom (S.succIso c) (S.succIso (a + b + c))
        (S.succIso (b + c)) (S.succIso (a + (b + c)))
        (S.eqToHom_whiskerRight_succIso (Nat.add_assoc a b c).symm)
        (mulIso_assoc a b c)

/-! ### The graded multiplication of global sections -/

/-- The product of a global section of `L^{⊗ a}` and a global section of `L^{⊗ b}`, as a
global section of `L^{⊗ (a + b)}`. -/
noncomputable def sectionMul {a b : ℕ} (s : 𝟙_ C ⟶ S.obj a) (t : 𝟙_ C ⟶ S.obj b) :
    𝟙_ C ⟶ S.obj (a + b) :=
  sectionTensor s t ≫ (S.mulIso a b).hom

/-- The unit global section, in degree zero. -/
noncomputable def sectionOne : 𝟙_ C ⟶ S.obj 0 := S.objZeroIso.inv

end PowerSystem

end DCAG.Monoidal

namespace DCAG.SheafOfModules.Invertible

attribute [local instance] DCAG.SheafOfModules.monoidalCategory
  DCAG.SheafOfModules.braidedCategory DCAG.SheafOfModules.symmetricCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L]

/-- The non-negative integer tensor powers of an invertible sheaf of modules, as a power system
for the tensor product of sheaves of modules. The zeroth power is the tensor unit on the nose,
and the successor comparison is Tag 01CU's `tensorPowerSuccIso` read through the identification
of the monoidal tensor product with the tensor product sheaf. -/
@[implicit_reducible]
noncomputable def tensorPowerSystem :
    DCAG.Monoidal.PowerSystem
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
        where
  gen := L
  obj n := tensorPower O hO L (n : ℤ)
  objZeroIso := Iso.refl _
  succIso n := DCAG.SheafOfModules.tensorObjIso O hO _ _ ≪≫ tensorPowerSuccIso O hO L (n : ℤ)

/-- A morphism out of the tensor unit, read as a global section of a tensor power. -/
noncomputable def homToSection {n : ℕ}
    (f : 𝟙_ (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO))
      ⟶ tensorPower O hO L (n : ℤ)) : (tensorPower O hO L (n : ℤ)).sections :=
  _root_.SheafOfModules.unitHomEquiv _ f

/-- **The multiplication isomorphism `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}`** of Tag 01CU, for
non-negative exponents. -/
noncomputable def tensorPowerMulIso (a b : ℕ) :
    tensorPower O hO L (a : ℤ) ⊗ tensorPower O hO L (b : ℤ)
      ≅ tensorPower O hO L ((a + b : ℕ) : ℤ) :=
  (tensorPowerSystem O hO L).mulIso a b

/-- The multiplication isomorphism written with the tensor product sheaf of Tag 05NA, the form
in which the rest of the development of Tag 01CU is stated. -/
noncomputable def tensorSheafPowerMulIso (a b : ℕ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        ((tensorPower O hO L (a : ℤ)))).obj ((tensorPower O hO L (b : ℤ))))
      ≅ tensorPower O hO L ((a + b : ℕ) : ℤ) :=
  (DCAG.SheafOfModules.tensorObjIso O hO _ _).symm ≪≫ tensorPowerMulIso O hO L a b

/-- The multiplication isomorphisms are associative. -/
theorem tensorPowerMulIso_assoc (a b c : ℕ) :
    ((tensorPowerMulIso O hO L a b).hom ▷ tensorPower O hO L (c : ℤ))
        ≫ (tensorPowerMulIso O hO L (a + b) c).hom
      = (α_ _ _ _).hom
          ≫ (tensorPower O hO L (a : ℤ) ◁ (tensorPowerMulIso O hO L b c).hom)
          ≫ (tensorPowerMulIso O hO L a (b + c)).hom
          ≫ eqToHom (congrArg (fun k : ℕ => tensorPower O hO L (k : ℤ))
              (Nat.add_assoc a b c).symm) :=
  (tensorPowerSystem O hO L).mulIso_assoc a b c

/-- Transport of a global section along an equality of exponents. -/
noncomputable def sectionsCongr {m n : ℕ} (h : m = n)
    (s : (tensorPower O hO L (m : ℤ)).sections) : (tensorPower O hO L (n : ℤ)).sections :=
  _root_.SheafOfModules.sectionsMap
    (eqToHom (congrArg (fun k : ℕ => tensorPower O hO L (k : ℤ)) h)) s

/-- The unit global section of `L^{⊗ 0} = 𝒪_X`. -/
noncomputable def sectionOne : (tensorPower O hO L ((0 : ℕ) : ℤ)).sections :=
  homToSection O hO L (tensorPowerSystem O hO L).sectionOne

end DCAG.SheafOfModules.Invertible

end
