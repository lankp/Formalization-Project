/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.DoubleDegrees
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces

/-!
# Sections of the symmetric algebra of a quasi-coherent module over an affine open subset

For a quasi-coherent module $E$ on a scheme and an affine open subset $V$, the sections over $V$ of
the pieces of the graded algebra $\operatorname{Sym}(E)$ are the pieces of
$\operatorname{Sym}(\Gamma(V, E))$ (AxiomMath's
`AlgebraicGeometry.Scheme.Modules.symmetricAlgebraPieceEquiv`).  The inclusions into
$\operatorname{Sym}(\Gamma(V, E))$ are linear, multiplicative and compatible with restriction; the
same is recorded for $\operatorname{Sym}(E)$ with $E$ in degree two.

## Main definitions

* `AlgebraicGeometry.symPieceSections`: the inclusion $\Gamma(V, \operatorname{Sym}^i(E)) \to
  \operatorname{Sym}(\Gamma(V, E))$.
* `AlgebraicGeometry.doubledSections`: the same with $E$ in degree two.

## References

* [Stacks, Tag 01CG]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace PresheafOfModules

universe u

noncomputable section

namespace AlgebraicGeometry

/-- The ring $\Gamma(V, \mathcal{O}_X)$, in the form in which AxiomMath takes symmetric powers of
presheaves of modules.  It is an abbreviation, as is `modulePresheaf`, so that the module structures
on sections are found. -/
abbrev sectionRing (X : Scheme.{u}) (V : X.Opens) : RingCat.{u} :=
  (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj (op V)

/-- The presheaf underlying a module on a scheme, over the presheaf of rings of `sectionRing`.  It
is an abbreviation, so that the module structures on sections are found. -/
abbrev modulePresheaf {X : Scheme.{u}} (E : SheafOfModules.{u} X.ringCatSheaf) :
    PresheafOfModules.{u} (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat) := E.val

variable {X : Scheme.{u}} (E : SheafOfModules.{u} X.ringCatSheaf) [E.IsQuasicoherent]

variable {V : X.Opens} (hV : IsAffineOpen V)

/-- For $V$ affine and $E$ quasi-coherent, $\operatorname{Sym}^i(\Gamma(V, E)) \cong \Gamma(V,
\operatorname{Sym}^i(E))$: AxiomMath's `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraPieceEquiv`
([Stacks, Tag 01CG]) as a linear equivalence. -/
def symPowerSectionsEquiv (i : ℤ) :
    (symPowInt.{u, u, u, u} i (modulePresheaf E)).obj (op V) ≃ₗ[sectionRing X V]
      (modulePresheaf ((Scheme.Modules.symmetricAlgebra X E).piece i)).obj (op V) :=
  LinearEquiv.ofBijective (PresheafOfModules.Hom.app (sheafifyUnit (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj) (symPowInt.{u, u, u, u} i E.val)) (op V)).hom
    (Scheme.Modules.bijective_symmetricAlgebra_sheafifyUnit_of_isAffineOpen E hV i)

/-- The isomorphism `symPowerSectionsEquiv` is the sheafification map. -/
theorem symPowerSectionsEquiv_apply (i : ℤ)
    (x : (symPowInt.{u, u, u, u} i (modulePresheaf E)).obj (op V)) :
    symPowerSectionsEquiv E hV i x = PresheafOfModules.Hom.app (sheafifyUnit (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj) (symPowInt.{u, u, u, u} i E.val)) (op V) x := rfl

/-- For $V$ affine and $E$ quasi-coherent, the inclusion $\Gamma(V, \operatorname{Sym}^i(E)) \to
\operatorname{Sym}(\Gamma(V, E))$. -/
def symPieceSections (i : ℤ) :
    (modulePresheaf ((Scheme.Modules.symmetricAlgebra X E).piece i)).obj (op V) →ₗ[sectionRing X V]
      SymmetricAlgebra (sectionRing X V) ((modulePresheaf E).obj (op V)) :=
  (Submodule.subtype (SymPow.symmetricPowerInt i (sectionRing X V)
    ((modulePresheaf E).obj (op V)))) ∘ₗ (symPowerSectionsEquiv E hV i).symm.toLinearMap

/-- The value of `symPieceSections` on the image of an element of $\operatorname{Sym}^i(\Gamma(V,
E))$. -/
theorem symPieceSections_equiv (i : ℤ)
    (x : (symPowInt.{u, u, u, u} i (modulePresheaf E)).obj (op V)) :
    symPieceSections E hV i (symPowerSectionsEquiv E hV i x) = symPowIntVal.{u, u, u, u} x :=
  congrArg symPowIntVal.{u, u, u, u} ((symPowerSectionsEquiv E hV i).symm_apply_apply x)

/-- The map `symPieceSections` takes values in $\operatorname{Sym}^i(\Gamma(V, E))$. -/
theorem symPieceSections_mem (i : ℤ) (y) : symPieceSections E hV i y ∈
      SymPow.symmetricPowerInt i (sectionRing X V) ((modulePresheaf E).obj (op V)) :=
  ((symPowerSectionsEquiv E hV i).symm y).2

/-- The maps `symPieceSections` are multiplicative. -/
theorem symPieceSections_mul (i j : ℤ) (y z) :
    symPieceSections E hV (i + j)
        (((Scheme.Modules.symmetricAlgebra X E).mul i j).app (op V) y z) =
      symPieceSections E hV i y * symPieceSections E hV j z := by
  obtain ⟨y, rfl⟩ := (symPowerSectionsEquiv E hV i).surjective y
  obtain ⟨z, rfl⟩ := (symPowerSectionsEquiv E hV j).surjective z
  rw [symPieceSections_equiv, symPieceSections_equiv]
  refine (congrArg _ ((symPowIntGradedAlgebra.{u, u, u, u} E.val).sheafify_mul_unit
    (𝟙 X.ringCatSheaf.obj) i j (op V) y z)).trans ?_
  exact symPieceSections_equiv E hV (i + j) _

/-- The maps `symPieceSections` preserve the unit. -/
theorem symPieceSections_one :
    symPieceSections E hV 0 ((Scheme.Modules.symmetricAlgebra X E).one.eval (op V)) = 1 :=
  symPieceSections_equiv E hV 0 _

/-- The maps `symPieceSections` commute with restriction to a smaller affine open subset. -/
theorem symPieceSections_res {V' : X.Opens} (hV' : IsAffineOpen V') (h : V' ≤ V)
    (i : ℤ) (y) :
    symPieceSections E hV' i
        (((Scheme.Modules.symmetricAlgebra X E).piece i).val.map (homOfLE h).op y) =
      SymmetricAlgebra.mapₛₗ ((X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).map (homOfLE h).op).hom
        ((modulePresheaf E).restrictₛₗ (homOfLE h).op) (symPieceSections E hV i y) := by
  obtain ⟨y, rfl⟩ := (symPowerSectionsEquiv E hV i).surjective y
  rw [symPieceSections_equiv]
  refine (congrArg _ (PresheafOfModules.naturality_apply (sheafifyUnit (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj) (symPowInt.{u, u, u, u} i E.val)) (homOfLE h).op y).symm).trans ?_
  exact symPieceSections_equiv E hV' i _

/-- The map `symPieceSections` in degree one on a section of $E$. -/
theorem symPieceSections_gen (v : (modulePresheaf E).obj (op V)) :
    symPieceSections E hV 1 ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op V) v) =
      SymmetricAlgebra.ι (sectionRing X V) ((modulePresheaf E).obj (op V)) v := by
  refine (congrArg (symPieceSections E hV 1) ?_).trans (symPieceSections_equiv E hV 1
    (PresheafOfModules.Hom.app (symPowIntGen.{u, u, u, u} (modulePresheaf E)) (op V) v))
  exact (congrArg (fun t ↦ ((symPowIntGradedAlgebra.{u, u, u, u} E.val).sheafifyGen
    (𝟙 X.ringCatSheaf.obj) (symPowIntGen.{u, u, u, u} E.val)).val.app (op V) t)
      (sheafifyCounitIso_inv_apply (𝟙 X.ringCatSheaf.obj) E (op V) v)).trans
    ((symPowIntGradedAlgebra.{u, u, u, u} E.val).sheafifyGen_unit (𝟙 X.ringCatSheaf.obj)
      (symPowIntGen.{u, u, u, u} E.val) (op V) v)

/-! ### The generators in degree two -/

-- the symmetric algebra of `E`
local notation "𝒮" => Scheme.Modules.symmetricAlgebra X E

/-- For $V$ affine and $E$ quasi-coherent, the inclusion of the sections of the piece of degree $m$
of $\operatorname{Sym}(E)$, with $E$ in degree two, into $\operatorname{Sym}(\Gamma(V, E))$. -/
def doubledSections (m : ℤ) :
    (modulePresheaf ((𝒮).doubledPiece m)).obj (op V) →ₗ[sectionRing X V]
      SymmetricAlgebra (sectionRing X V) ((modulePresheaf E).obj (op V)) :=
  if h : Even m then symPieceSections E hV (m / 2) ∘ₗ
    (((𝒮).doubledPieceIso (m / 2) m (Int.two_mul_ediv_two_of_even h)).hom.val.app (op V)).hom
  else 0

/-- In degree $m = 2i$ the map `doubledSections` is `symPieceSections` in degree $i$. -/
theorem doubledSections_apply (i m : ℤ) (h : 2 * i = m) (y) :
    doubledSections E hV m y = symPieceSections E hV i
      (((𝒮).doubledPieceIso i m h).hom.val.app (op V) y) := by
  obtain rfl : i = m / 2 := by lia
  rw [doubledSections, dite_eq_left (h ▸ even_two_mul _)]
  rfl

/-- For $m = 2i$ every element of $\operatorname{Sym}^i(\Gamma(V, E))$ is a value of
`doubledSections` in degree $m$. -/
theorem exists_doubledSections_eq (i m : ℤ) (h : 2 * i = m)
    {a : SymmetricAlgebra (sectionRing X V) ((modulePresheaf E).obj (op V))}
    (ha : a ∈ SymPow.symmetricPowerInt i (sectionRing X V) ((modulePresheaf E).obj (op V))) :
    ∃ y, doubledSections E hV m y = a := by
  refine ⟨((𝒮).doubledPieceIso i m h).inv.val.app (op V)
    (symPowerSectionsEquiv E hV i ⟨a, ha⟩), ?_⟩
  rw [doubledSections_apply E hV i m h]
  refine (congrArg _ ((𝒮).doubledPieceIso_inv_hom_apply
    i m h _ _)).trans ?_
  exact symPieceSections_equiv E hV i _

/-- In odd degrees the map `doubledSections` is zero. -/
theorem doubledSections_of_not_even (m : ℤ) (h : ¬ Even m) : doubledSections E hV m = 0 :=
  dite_eq_right h

/-- The map `doubledSections` in degree $m = 2i$ takes values in $\operatorname{Sym}^i(\Gamma(V,
E))$. -/
theorem doubledSections_mem (i m : ℤ) (h : 2 * i = m)
    (y : (modulePresheaf ((𝒮).doubledPiece m)).obj (op V)) :
    doubledSections E hV m y ∈
      SymPow.symmetricPowerInt i (sectionRing X V) ((modulePresheaf E).obj (op V)) := by
  rw [doubledSections_apply E hV i m h]
  exact symPieceSections_mem E hV _ _

/-- The maps `doubledSections` are multiplicative. -/
theorem doubledSections_mul (i j l : ℤ) (h : i + j = l) (y z) :
    doubledSections E hV l (((𝒮).doubledMul i j l h).app (op V) y z) =
      doubledSections E hV i y * doubledSections E hV j z := by
  by_cases hij : Even i ∧ Even j
  · obtain ⟨⟨i', hi⟩, ⟨j', hj⟩⟩ := hij
    subst h
    rw [(𝒮).doubledMul_app i j _ i' j' (i' + j') rfl (by lia) (by lia) (by lia),
      doubledSections_apply E hV (i' + j') _ (by lia), doubledSections_apply E hV i' _ (by lia),
      doubledSections_apply E hV j' _ (by lia), (𝒮).doubledPieceIso_inv_hom_apply]
    exact symPieceSections_mul E hV i' j' _ _
  · rw [(𝒮).doubledMul_app_of_not_even _ _ _ _ hij, map_zero]
    rcases not_and_or.1 hij with h' | h'
    · rw [doubledSections_of_not_even E hV i h', LinearMap.zero_apply, zero_mul]
    · rw [doubledSections_of_not_even E hV j h', LinearMap.zero_apply, mul_zero]

/-- The maps `doubledSections` preserve the unit. -/
theorem doubledSections_one :
    doubledSections E hV 0 ((𝒮).doubledOne.eval (op V)) = 1 := by
  rw [doubledSections_apply E hV 0 0 rfl, (𝒮).doubledOne_eval, (𝒮).doubledPieceIso_inv_hom_apply]
  exact symPieceSections_one E hV

/-- The maps `doubledSections` commute with restriction to a smaller affine open subset. -/
theorem doubledSections_res {V' : X.Opens} (hV' : IsAffineOpen V') (h : V' ≤ V) (m : ℤ) (y) :
    doubledSections E hV' m (((𝒮).doubledPiece m).val.map (homOfLE h).op y) =
      SymmetricAlgebra.mapₛₗ ((X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).map (homOfLE h).op).hom
        ((modulePresheaf E).restrictₛₗ (homOfLE h).op) (doubledSections E hV m y) := by
  by_cases hm : Even m
  · have h2 := Int.two_mul_ediv_two_of_even hm
    refine (doubledSections_apply E hV' _ m h2 _).trans (Eq.trans ?_ (congrArg _
      (doubledSections_apply E hV _ m h2 y).symm))
    refine Eq.trans ?_ (symPieceSections_res E hV hV' h _ _)
    exact congrArg _ (PresheafOfModules.naturality_apply _ (homOfLE h).op y)
  · refine (LinearMap.congr_fun (doubledSections_of_not_even E hV' m hm) _).trans
      (Eq.trans ?_ (congrArg _
        (LinearMap.congr_fun (doubledSections_of_not_even E hV m hm) y).symm))
    exact (map_zero _).symm

end AlgebraicGeometry
