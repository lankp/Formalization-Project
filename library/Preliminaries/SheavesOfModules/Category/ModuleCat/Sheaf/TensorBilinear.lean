/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorBilinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules

/-!
# Bilinear pairings of sheaves of modules

## Main definitions

* `DCAG.SheafOfModules.pairingApp`: the value of a pairing of sheaves of sets on two sections.
* `DCAG.SheafOfModules.IsBilinearPairing`: a morphism `A × B ⟶ N` of sheaves of sets is bilinear on
  sections.
* `DCAG.SheafOfModules.pairingOfTensorHom`: the pairing `(a, b) ↦ t(a ⊗ b)` of a morphism `t` out of
  the presheaf tensor product.
* `DCAG.SheafOfModules.tensorHomOfPairing`: the morphism out of the presheaf tensor product of a
  bilinear pairing.
* `DCAG.SheafOfModules.bilinearEquivPresheafTensorHom`: the bilinear pairings of `A` and `B` with
  values in `N` are the morphisms from the presheaf tensor product to `N`.

## Main results

* `DCAG.SheafOfModules.isBilinearPairing_iff_squares`: a pairing is bilinear if and only if the four
  diagrams commute.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 0GIG](https://stacks.math.columbia.edu/tag/0GIG)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules

universe w v u

namespace DCAG.SheafOfModules

/-! ## Scalars through a linear map out of a tensor product

These two lemmas are stated for a linear map between plain types over a single `[CommRing R]`
instance, following
`Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison` and for the same
reason: a ring of sections of a presheaf of commutative rings, read through
`forget₂ CommRingCat RingCat`, carries two definitionally equal `CommRing` structures, and a
`map_smul` elaborated against the goal picks the wrong one. -/

section Aux

open scoped TensorProduct

variable {R : Type w} [CommRing R] {M N P : Type w} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear map out of a tensor product is additive in the first factor. -/
private lemma map_add_tmul (g : (M ⊗[R] N) →ₗ[R] P) (m m' : M) (n : N) :
    g ((m + m') ⊗ₜ[R] n) = g (m ⊗ₜ[R] n) + g (m' ⊗ₜ[R] n) := by
  rw [TensorProduct.add_tmul, map_add]

/-- A linear map out of a tensor product is additive in the second factor. -/
private lemma map_tmul_add (g : (M ⊗[R] N) →ₗ[R] P) (m : M) (n n' : N) :
    g (m ⊗ₜ[R] (n + n')) = g (m ⊗ₜ[R] n) + g (m ⊗ₜ[R] n') := by
  rw [TensorProduct.tmul_add, map_add]

end Aux

/-! ## Extensionality for morphisms out of a triple product of sheaves of sets -/

section Ext

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Two morphisms out of `(X ⨯ Y) ⨯ Z` are equal if they agree on sections. -/
lemma hom_ext_prodProd {X Y Z E : Sheaf J (Type w)} {m m' : (X ⨯ Y) ⨯ Z ⟶ E}
    (h : ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z),
      (sectionsFunctor J U).map m (Functor.prodObjMk (Functor.prodObjMk x y) z) =
        (sectionsFunctor J U).map m' (Functor.prodObjMk (Functor.prodObjMk x y) z)) :
    m = m' := by
  refine hom_ext_sections fun U s ↦ ?_
  have e : s = Functor.prodObjMk (P := sectionsFunctor J U)
      (Functor.prodObjMk
        ((sectionsFunctor J U).map prod.fst ((sectionsFunctor J U).map prod.fst s))
        ((sectionsFunctor J U).map prod.snd ((sectionsFunctor J U).map prod.fst s)))
      ((sectionsFunctor J U).map prod.snd s) := by simp
  rw [e]
  exact h U _ _ _

/-- Two morphisms out of `X ⨯ (Y ⨯ Z)` are equal if they agree on sections. -/
lemma hom_ext_prodProd' {X Y Z E : Sheaf J (Type w)} {m m' : X ⨯ (Y ⨯ Z) ⟶ E}
    (h : ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z),
      (sectionsFunctor J U).map m (Functor.prodObjMk x (Functor.prodObjMk y z)) =
        (sectionsFunctor J U).map m' (Functor.prodObjMk x (Functor.prodObjMk y z))) :
    m = m' := by
  refine hom_ext_sections fun U s ↦ ?_
  have e : s = Functor.prodObjMk (P := sectionsFunctor J U)
      ((sectionsFunctor J U).map prod.fst s)
      (Functor.prodObjMk
        ((sectionsFunctor J U).map prod.fst ((sectionsFunctor J U).map prod.snd s))
        ((sectionsFunctor J U).map prod.snd ((sectionsFunctor J U).map prod.snd s))) := by simp
  rw [e]
  exact h U _ _ _

/-- Two morphisms out of `(X ⨯ Y) ⨯ Z` are equal if and only if they agree on sections. -/
private lemma eq_iff_forall_prodProd {X Y Z E : Sheaf J (Type w)} {m m' : (X ⨯ Y) ⨯ Z ⟶ E} :
    m = m' ↔ ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z),
      (sectionsFunctor J U).map m (Functor.prodObjMk (Functor.prodObjMk x y) z) =
        (sectionsFunctor J U).map m' (Functor.prodObjMk (Functor.prodObjMk x y) z) :=
  ⟨fun h _ _ _ _ ↦ by rw [h], hom_ext_prodProd⟩

/-- Two morphisms out of `X ⨯ (Y ⨯ Z)` are equal if and only if they agree on sections. -/
private lemma eq_iff_forall_prodProd' {X Y Z E : Sheaf J (Type w)} {m m' : X ⨯ (Y ⨯ Z) ⟶ E} :
    m = m' ↔ ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z),
      (sectionsFunctor J U).map m (Functor.prodObjMk x (Functor.prodObjMk y z)) =
        (sectionsFunctor J U).map m' (Functor.prodObjMk x (Functor.prodObjMk y z)) :=
  ⟨fun h _ _ _ _ ↦ by rw [h], hom_ext_prodProd'⟩

end Ext

/-! ## Bilinear pairings of the underlying sheaves of sets -/

section Pairing

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w})

variable {A B N : SheafOfModules.{w} R}

/-- The value of a pairing of sheaves of sets on two sections. -/
def pairingApp (q : moduleSheaf R A ⨯ moduleSheaf R B ⟶ moduleSheaf R N) (U : Cᵒᵖ)
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)) :
    (sectionsFunctor J U).obj (moduleSheaf R N) :=
  (sectionsFunctor J U).map q (Functor.prodObjMk a b)

variable (q : moduleSheaf R A ⨯ moduleSheaf R B ⟶ moduleSheaf R N)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- A pairing commutes with restriction. -/
lemma pairingApp_sectionsRestrict {U V : Cᵒᵖ} (g : U ⟶ V)
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)) :
    (sectionsRestrict (J := J) g).app (moduleSheaf R N) (pairingApp R q U a b) =
      pairingApp R q V ((sectionsRestrict (J := J) g).app (moduleSheaf R A) a)
        ((sectionsRestrict (J := J) g).app (moduleSheaf R B) b) := by
  let θ : sectionsFunctor.{w} J U ⟶ sectionsFunctor.{w} J V := sectionsRestrict (J := J) g
  have h₁ := Functor.natTrans_app_map_apply θ q
    (Functor.prodObjMk (P := sectionsFunctor J U)
      (A := moduleSheaf R A) (B := moduleSheaf R B) a b)
  have h₂ := Functor.prodObjMk_naturality (Q := sectionsFunctor J V) θ
    (A := moduleSheaf R A) (B := moduleSheaf R B) a b
  rwa [h₂] at h₁

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- A pairing commutes with the restriction maps of the modules. -/
lemma pairingApp_naturality {U V : Cᵒᵖ} (g : U ⟶ V)
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)) :
    N.val.map g (pairingApp R q U a b) =
      pairingApp R q V (A.val.map g a) (B.val.map g b) :=
  pairingApp_sectionsRestrict R q g a b

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- Two pairings are equal if they agree on sections. -/
lemma pairing_ext {q q' : moduleSheaf R A ⨯ moduleSheaf R B ⟶ moduleSheaf R N}
    (h : ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B)),
      pairingApp R q U a b = pairingApp R q' U a b) : q = q' := by
  refine hom_ext_sections fun U s ↦ ?_
  rw [← Functor.prodObjMk_map_fst_map_snd (P := sectionsFunctor J U)
    (A := moduleSheaf R A) (B := moduleSheaf R B) s]
  exact h U _ _

/-- A morphism `A × B ⟶ N` of sheaves of sets is bilinear on sections. -/
@[stacks_fixed 0GIG "the bilinear maps"]
structure IsBilinearPairing (q : moduleSheaf R A ⨯ moduleSheaf R B ⟶ moduleSheaf R N) :
    Prop where
  /-- The pairing is additive in its first argument. -/
  add_left : ∀ (U : Cᵒᵖ) (a a' : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)),
    pairingApp R q U (a + a') b = pairingApp R q U a b + pairingApp R q U a' b
  /-- The pairing is additive in its second argument. -/
  add_right : ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b b' : (sectionsFunctor J U).obj (moduleSheaf R B)),
    pairingApp R q U a (b + b') = pairingApp R q U a b + pairingApp R q U a b'
  /-- Scalars come out of the first argument of the pairing. -/
  smul_left : ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)),
    pairingApp R q U (r • a) b = r • pairingApp R q U a b
  /-- Scalars come out of the second argument of the pairing. -/
  smul_right : ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)),
    pairingApp R q U a (r • b) = r • pairingApp R q U a b

end Pairing

/-! ## Bilinearity as four commuting squares -/

section Squares

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) {A B N : SheafOfModules.{w} R}
  (q : moduleSheaf R A ⨯ moduleSheaf R B ⟶ moduleSheaf R N)

/-- The diagram for additivity in the first argument commutes. -/
def addLeftSquare : Prop :=
  prod.map (moduleAddHom R A) (𝟙 (moduleSheaf R B)) ≫ q =
    prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ q)
        (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ q) ≫ moduleAddHom R N

/-- The diagram for additivity in the second argument commutes. -/
def addRightSquare : Prop :=
  prod.map (𝟙 (moduleSheaf R A)) (moduleAddHom R B) ≫ q =
    prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ q)
        (prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ q) ≫ moduleAddHom R N

/-- The diagram for scalars in the first argument commutes. -/
def smulLeftSquare : Prop :=
  prod.map (moduleSMulHom R A) (𝟙 (moduleSheaf R B)) ≫ q =
    prod.lift (prod.fst ≫ prod.fst) (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ q) ≫
      moduleSMulHom R N

/-- The diagram for scalars in the second argument commutes. -/
def smulRightSquare : Prop :=
  prod.map (𝟙 (moduleSheaf R A)) (moduleSMulHom R B) ≫ q =
    prod.lift (prod.snd ≫ prod.fst) (prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ q) ≫
      moduleSMulHom R N

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The diagram `addLeftSquare` commutes if and only if the pairing is additive in the first
argument. -/
lemma addLeftSquare_iff :
    addLeftSquare R q ↔ ∀ (U : Cᵒᵖ) (a a' : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B)),
      pairingApp R q U (a + a') b = pairingApp R q U a b + pairingApp R q U a' b := by
  unfold addLeftSquare
  rw [eq_iff_forall_prodProd]
  simp only [pairingApp, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleAddHom]

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The diagram `addRightSquare` commutes if and only if the pairing is additive in the second
argument. -/
lemma addRightSquare_iff :
    addRightSquare R q ↔ ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b b' : (sectionsFunctor J U).obj (moduleSheaf R B)),
      pairingApp R q U a (b + b') = pairingApp R q U a b + pairingApp R q U a b' := by
  unfold addRightSquare
  rw [eq_iff_forall_prodProd']
  simp only [pairingApp, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleAddHom]

/-- The diagram `smulLeftSquare` commutes if and only if scalars come out of the first argument. -/
lemma smulLeftSquare_iff :
    smulLeftSquare R q ↔ ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
      (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B)),
      pairingApp R q U (r • a) b = r • pairingApp R q U a b := by
  unfold smulLeftSquare
  rw [eq_iff_forall_prodProd]
  simp only [pairingApp, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleSMulHom]

/-- The diagram `smulRightSquare` commutes if and only if scalars come out of the second argument.
-/
lemma smulRightSquare_iff :
    smulRightSquare R q ↔ ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
      (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B)),
      pairingApp R q U a (r • b) = r • pairingApp R q U a b := by
  unfold smulRightSquare
  rw [eq_iff_forall_prodProd']
  simp only [pairingApp, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleSMulHom]
  exact ⟨fun h U r a b ↦ h U a r b, fun h U a r b ↦ h U r a b⟩

/-- A pairing is bilinear if and only if the four diagrams commute. -/
@[stacks 0GIG "the second characterisation of the section: a pairing is bilinear if and only if
certain diagrams of maps of sheaves of sets commute, imitating the usual axioms for bilinear
maps of modules. The diagram displayed in the section, for `f(x + y, z) = f(x, z) + f(y, z)`,
is `addLeftSquare`. Over an arbitrary site rather than only the opens of a ringed space"]
lemma isBilinearPairing_iff_squares :
    IsBilinearPairing R q ↔ addLeftSquare R q ∧ addRightSquare R q ∧
      smulLeftSquare R q ∧ smulRightSquare R q := by
  rw [addLeftSquare_iff, addRightSquare_iff, smulLeftSquare_iff, smulRightSquare_iff]
  exact ⟨fun h ↦ ⟨h.add_left, h.add_right, h.smul_left, h.smul_right⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end Squares

/-! ## Bilinear pairings and the objectwise tensor product -/

section PresheafTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {hO : Presheaf.IsSheaf J
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O)}
  {A B N : SheafOfModules.{w} (commRingSheaf J O hO)}

/-- The pairing `(a, b) ↦ t(a ⊗ b)` of a morphism `t` out of the presheaf tensor product. -/
def pairingOfTensorHom (t : A.val ⊗ B.val ⟶ N.val) :
    moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B ⟶
      moduleSheaf (commRingSheaf J O hO) N :=
  binaryOpHom (fun U (a : A.val.obj U) (b : B.val.obj U) ↦
      t.app U (a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b))
    (fun {U _} g a b ↦ (PresheafOfModules.naturality_apply t g
      (a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b)).symm)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The pairing `pairingOfTensorHom` on sections. -/
@[simp]
lemma pairingApp_pairingOfTensorHom (t : A.val ⊗ B.val ⟶ N.val) (U : Cᵒᵖ)
    (a : A.val.obj U) (b : B.val.obj U) :
    pairingApp (commRingSheaf J O hO) (pairingOfTensorHom t) U a b =
      t.app U (a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) :=
  sectionsFunctor_map_binaryOpHom
    (A := moduleSheaf (commRingSheaf J O hO) A)
    (B := moduleSheaf (commRingSheaf J O hO) B)
    (E := moduleSheaf (commRingSheaf J O hO) N) _ _ U a b

/-- The pairing `pairingOfTensorHom` is bilinear. -/
lemma isBilinearPairing_pairingOfTensorHom (t : A.val ⊗ B.val ⟶ N.val) :
    IsBilinearPairing (commRingSheaf J O hO) (pairingOfTensorHom t) where
  add_left U a a' b := by
    rw [pairingApp_pairingOfTensorHom t U (a + a') b,
      pairingApp_pairingOfTensorHom t U a b, pairingApp_pairingOfTensorHom t U a' b]
    exact map_add_tmul (t.app U).hom a a' b
  add_right U a b b' := by
    rw [pairingApp_pairingOfTensorHom t U a (b + b'),
      pairingApp_pairingOfTensorHom t U a b, pairingApp_pairingOfTensorHom t U a b']
    exact map_tmul_add (t.app U).hom a b b'
  smul_left U r a b := by
    rw [pairingApp_pairingOfTensorHom t U (r • a) b, pairingApp_pairingOfTensorHom t U a b]
    exact DCAG.RingedSpace.map_smul_tmul (t.app U).hom r a b
  smul_right U r a b := by
    rw [pairingApp_pairingOfTensorHom t U a (r • b), pairingApp_pairingOfTensorHom t U a b]
    exact DCAG.RingedSpace.map_tmul_smul (t.app U).hom r a b

/-- The morphism out of the presheaf tensor product of a bilinear pairing. -/
def tensorHomOfPairing
    {q : moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B ⟶
      moduleSheaf (commRingSheaf J O hO) N}
    (hq : IsBilinearPairing (commRingSheaf J O hO) q) : A.val ⊗ B.val ⟶ N.val where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun (a : A.val.obj U) (b : B.val.obj U) ↦ pairingApp (commRingSheaf J O hO) q U a b)
    (hq.add_left U) (hq.smul_left U) (hq.add_right U) (hq.smul_right U)
  naturality {_ _} g := ModuleCat.MonoidalCategory.tensor_ext fun a b ↦
    (pairingApp_naturality (commRingSheaf J O hO) q g a b).symm

/-- The morphism `tensorHomOfPairing` sends `a ⊗ b` to the value of the pairing. -/
lemma tensorHomOfPairing_app_tmul
    {q : moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B ⟶
      moduleSheaf (commRingSheaf J O hO) N}
    (hq : IsBilinearPairing (commRingSheaf J O hO) q) (U : Cᵒᵖ)
    (a : A.val.obj U) (b : B.val.obj U) :
    (tensorHomOfPairing hq).app U
        (a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) =
      pairingApp (commRingSheaf J O hO) q U a b := rfl

/-- The bilinear pairings of `A` and `B` with values in `N` are the morphisms from the presheaf
tensor product to `N`. -/
def bilinearEquivPresheafTensorHom :
    { q : moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B ⟶
        moduleSheaf (commRingSheaf J O hO) N //
      IsBilinearPairing (commRingSheaf J O hO) q } ≃ (A.val ⊗ B.val ⟶ N.val) where
  toFun q := tensorHomOfPairing q.2
  invFun t := ⟨pairingOfTensorHom t, isBilinearPairing_pairingOfTensorHom t⟩
  left_inv q := Subtype.ext (pairing_ext _ fun U a b ↦
    pairingApp_pairingOfTensorHom (tensorHomOfPairing q.2) U a b)
  right_inv t := PresheafOfModules.hom_ext fun U ↦
    ModuleCat.MonoidalCategory.tensor_ext fun a b ↦
      pairingApp_pairingOfTensorHom t U a b

end PresheafTensor

end DCAG.SheafOfModules

end
