/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# The opposite of the derived category

Let `𝒜` be an abelian category. Passing to opposite categories reads a cochain complex backwards:
the opposite of the category of cochain complexes of `𝒜` is the category of cochain complexes of
`𝒜ᵒᵖ` (`CochainComplex.opEquivalence`), the degree `i` becoming the degree `-i`. This file carries
that duality up to the homotopy category and to the derived category, as equivalences

`K(𝒜)ᵒᵖ ≌ K(𝒜ᵒᵖ)` and `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)`

compatible with the localization functors, and proves the three compatibilities of the second one
with the canonical t-structure of the derived category: the cohomology in degree `i` becomes the
cohomology in degree `-i`, an object cohomologically `≤ i` becomes one cohomologically `≥ -i`, and
the truncation `τ_{≤ i}` becomes the truncation `τ_{≥ -i}`, compatibly with the canonical maps.

## Main results

* `CochainComplex.quasiIso_opEquivalence_functor_map_iff`: a morphism of cochain complexes is a
  quasi-isomorphism exactly when the opposite morphism is one, and
  `CochainComplex.homotopyEquivalences_opEquivalence_functor_map_iff` for homotopy equivalences.
* `CochainComplex.homologyOpNatIso`: the homology of the opposite complex in degree `m` is the
  opposite of the homology of the complex in degree `-m`.
* `DerivedCategory.derivedOpEquivalence`: the duality `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)`.
* `DerivedCategory.derivedHomologyOpNatIso`: the homology exchange in the derived category.
* `DerivedCategory.isGE_derivedOpEquivalence_functor_obj_iff` and
  `DerivedCategory.isLE_derivedOpEquivalence_functor_obj_iff`: the exchange of the two bounds of
  the canonical t-structure.

## Implementation notes

Neither equivalence is constructed; both come from the uniqueness of localizations.
`Q : CochainComplex 𝒜 ℤ ⥤ D(𝒜)` localizes the quasi-isomorphisms, hence `Q.op` localizes their
opposites (`CategoryTheory.Functor.IsLocalization.op`), and the duality of complexes matches the
opposites of the quasi-isomorphisms of `𝒜` with the quasi-isomorphisms of `𝒜ᵒᵖ`, so that
`DerivedCategory.opQ : CochainComplex 𝒜ᵒᵖ ℤ ⥤ D(𝒜)ᵒᵖ` is a second localization of
`CochainComplex 𝒜ᵒᵖ ℤ` at the quasi-isomorphisms, which `Localization.uniq` compares with `Q`.
`HomotopyCategory.opQuotient` and `HomotopyCategory.homotopyOpEquivalence` are the same
construction one level down, for the homotopy equivalences.

What this yields is an equivalence of plain categories: it is not shown here to be triangulated,
and none of the three compatibilities needs it to be. The homology exchange is transported from
the level of complexes, where the short complex computing the homology of the opposite complex in
degree `m` **is** the opposite of the one computing the homology of the original complex in degree
`-m` (`CochainComplex.shortComplexOpBridge`, an equality of functors, so that
`CochainComplex.homologyOpNatIso` inherits no naturality obligation), and is then lifted along the
localization with `Localization.liftNatIso`. The bounds exchange follows from it, both bounds being
the vanishing of homology outside a range (`DerivedCategory.isGE_iff`, `DerivedCategory.isLE_iff`).
The truncation exchange rests only on the universal properties of the truncations: an object which
is `≥ n` and receives a map from `X` through which every map from `X` to an object `≥ n` factors
uniquely *is* `τ_{≥ n} X` (`CategoryTheory.Triangulated.TStructure.exists_isoTruncGE`, and its
dual `exists_isoTruncLE`), and the transported truncation has that property because the duality is
fully faithful and exchanges the two bounds. Only the existence of the comparison isomorphism is
asserted, the factorizations that produce it depending on no choice.

## References

* `Mathlib/Algebra/Homology/CochainComplexOpposite.lean`, the duality of cochain complexes
* `Mathlib/Algebra/Homology/Opposite.lean`, the homology of an opposite complex
* `Mathlib/CategoryTheory/Localization/Opposite.lean`, the opposite of a localization functor
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- Under the duality `(CochainComplex 𝒞 ℤ)ᵒᵖ ≌ CochainComplex 𝒞ᵒᵖ ℤ` of
`CochainComplex.opEquivalence`, a morphism of cochain complexes is a quasi-isomorphism in
degree `n` exactly when the opposite morphism is one in the opposite degree `m = -n`: the
short complex computing the homology of the opposite complex in degree `m` is the one computing
the homology of the original in degree `n`, read through `ShortComplex.opMap`. -/
public lemma quasiIsoAt_opEquivalence_functor_map_iff {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (n m : ℤ) (hm : n + m = 0) :
    QuasiIsoAt ((CochainComplex.opEquivalence C).functor.map f.op) m ↔ QuasiIsoAt f n := by
  obtain rfl : n = -m := by omega
  rw [quasiIsoAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp),
    quasiIsoAt_iff' f (-(m + 1)) (-m) (-(m - 1))
      (by grind [CochainComplex.prev]) (by grind [CochainComplex.next]),
    ← ShortComplex.quasiIso_opMap_iff ((HomologicalComplex.shortComplexFunctor' C
      (ComplexShape.up ℤ) (-(m + 1)) (-m) (-(m - 1))).map f)]
  exact ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _ (Iso.refl _)

/-- A morphism of cochain complexes is a quasi-isomorphism exactly when its image under the
duality `(CochainComplex 𝒞 ℤ)ᵒᵖ ≌ CochainComplex 𝒞ᵒᵖ ℤ` is one. -/
public lemma quasiIso_opEquivalence_functor_map_iff {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso ((CochainComplex.opEquivalence C).functor.map f.op) ↔ QuasiIso f := by
  rw [quasiIso_iff, quasiIso_iff]
  exact ⟨fun h n ↦ (quasiIsoAt_opEquivalence_functor_map_iff f n (-n) (by omega)).1 (h (-n)),
    fun h m ↦ (quasiIsoAt_opEquivalence_functor_map_iff f (-m) m (by omega)).2 (h (-m))⟩

/-- The short complex computing the homology of the opposite complex in degree `m` **is** the
opposite of the one computing the homology of the original complex in degree `-m`: both are
`Xᵒᵖ(-(m+1)) ⟶ Xᵒᵖ(-m) ⟶ Xᵒᵖ(-(m-1))`, read in the two possible orders.

The two functors are equal, not merely isomorphic, once the three degrees are named explicitly
with `shortComplexFunctor'` instead of being produced by `ComplexShape.prev` and
`ComplexShape.next`; so `Iso.refl` bridges them and `homologyOpNatIso` below inherits no
naturality obligation. Building the comparison pointwise instead does not work: the naturality
square of `ShortComplex.homologyOpIso` then asks for exactly this equality of short complexes at
`implicit` transparency, where it does not hold. -/
public def shortComplexOpBridge (m : ℤ) :
    (CochainComplex.opEquivalence C).functor ⋙
        HomologicalComplex.shortComplexFunctor' Cᵒᵖ (ComplexShape.up ℤ) (m - 1) m (m + 1) ≅
      (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ)
          (-(m + 1)) (-m) (-(m - 1))).op ⋙ ShortComplex.opFunctor C :=
  Iso.refl _

/-- **The homology exchange, at the level of complexes.** Under the duality
`(CochainComplex 𝒞 ℤ)ᵒᵖ ≌ CochainComplex 𝒞ᵒᵖ ℤ`, the homology of the opposite complex in degree
`m` is the opposite of the homology of the complex in degree `-m`, naturally in the complex.

The three steps are: name the degrees explicitly (`natIsoSc'`), exchange the two short complexes
(`shortComplexOpBridge`, an equality of functors), and exchange homology of a short complex with
the opposite of homology (`ShortComplex.homologyFunctorOpNatIso`). -/
public noncomputable def homologyOpNatIso (m : ℤ) :
    (CochainComplex.opEquivalence C).functor ⋙
        HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.up ℤ) m ≅
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-m)).op :=
  Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).functor
      (Functor.isoWhiskerRight
        (HomologicalComplex.natIsoSc' Cᵒᵖ (ComplexShape.up ℤ) (m - 1) m (m + 1)
          (by simp) (by simp)) (ShortComplex.homologyFunctor Cᵒᵖ)) ≪≫
    Functor.isoWhiskerRight (shortComplexOpBridge m) (ShortComplex.homologyFunctor Cᵒᵖ) ≪≫
    Functor.isoWhiskerLeft
      ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ)
        (-(m + 1)) (-m) (-(m - 1))).op) (ShortComplex.homologyFunctorOpNatIso C).symm ≪≫
    NatIso.op (Functor.isoWhiskerRight
      (HomologicalComplex.natIsoSc' C (ComplexShape.up ℤ) (-(m + 1)) (-m) (-(m - 1))
        (by simp; ring) (by simp; ring)) (ShortComplex.homologyFunctor C))

/-- `homologyOpNatIso` read from the side of the inverse functor of the duality: the homology of
a complex of `𝒞ᵒᵖ` in degree `m` is the opposite of the homology in degree `-m` of the complex
of `𝒞` it comes from. -/
public noncomputable def homologyOpNatIso' (m : ℤ) :
    HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.up ℤ) m ≅
      (CochainComplex.opEquivalence C).inverse ⋙
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-m)).op :=
  ((CochainComplex.opEquivalence C).invFunIdAssoc
      (HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.up ℤ) m)).symm ≪≫
    Functor.isoWhiskerLeft _ (homologyOpNatIso m)

/-- A localization `L` at `W` yields a localization `opEquivalence.inverse ⋙ L.op` at any
isomorphism-closed `W'` whose members are exactly the images of the members of `W.op`. -/
private lemma isLocalization_inverse_comp_op {D : Type u₂} [Category.{v₂} D]
    (L : CochainComplex C ℤ ⥤ D) (W : MorphismProperty (CochainComplex C ℤ))
    (W' : MorphismProperty (CochainComplex Cᵒᵖ ℤ)) [L.IsLocalization W] [W'.RespectsIso]
    (h : ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L),
      W' ((CochainComplex.opEquivalence C).functor.map f.op) ↔ W f) :
    ((CochainComplex.opEquivalence C).inverse ⋙ L.op).IsLocalization W' := by
  refine Functor.IsLocalization.of_equivalence_source L.op W.op _ _
    (CochainComplex.opEquivalence C) ?_ ?_ ?_
  · rintro ⟨K⟩ ⟨L⟩ f hf
    exact MorphismProperty.le_isoClosure _ _ ((h f.unop).2 hf)
  · rintro K L' g hg
    have hW : W ((CochainComplex.opEquivalence C).inverse.map g).unop := by
      rw [← h]
      have key : (CochainComplex.opEquivalence C).functor.map
          (((CochainComplex.opEquivalence C).inverse.map g).unop).op =
          (CochainComplex.opEquivalence C).counitIso.hom.app K ≫ g ≫
            (CochainComplex.opEquivalence C).counitIso.inv.app L' := by
        simp
      rw [key]
      exact (MorphismProperty.arrow_mk_iso_iff _
        (Arrow.isoMk ((CochainComplex.opEquivalence C).counitIso.app K)
          ((CochainComplex.opEquivalence C).counitIso.app L') (by simp))).2 hg
    have := Localization.inverts L W _ hW
    exact (inferInstance : IsIso (L.map ((CochainComplex.opEquivalence C).inverse.map g).unop).op)
  · exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CochainComplex.opEquivalence C).unitIso.symm _ ≪≫
      Functor.leftUnitor _

end CochainComplex

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory C]

/-- The localization functor `CochainComplex 𝒜ᵒᵖ ℤ ⥤ D(𝒜)ᵒᵖ`: the localization functor
`Q : CochainComplex 𝒜 ℤ ⥤ D(𝒜)` read in the opposite categories, transported along the duality
`CochainComplex 𝒜ᵒᵖ ℤ ≌ (CochainComplex 𝒜 ℤ)ᵒᵖ` of `CochainComplex.opEquivalence`. -/
public noncomputable def opQ : CochainComplex Cᵒᵖ ℤ ⥤ (DerivedCategory C)ᵒᵖ :=
  (CochainComplex.opEquivalence C).inverse ⋙ (DerivedCategory.Q (C := C)).op

/-- `opQ` is a localization functor for the quasi-isomorphisms of `CochainComplex 𝒜ᵒᵖ ℤ`. Indeed
`Q.op` is one for the opposites of the quasi-isomorphisms of `CochainComplex 𝒜 ℤ`
(`CategoryTheory.Functor.IsLocalization.op`), and the duality
`CochainComplex 𝒜ᵒᵖ ℤ ≌ (CochainComplex 𝒜 ℤ)ᵒᵖ` matches the two classes of morphisms by
`CochainComplex.quasiIso_opEquivalence_functor_map_iff`. -/
public lemma isLocalization_opQ :
    (opQ (C := C)).IsLocalization (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ)) := by
  exact CochainComplex.isLocalization_inverse_comp_op DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _
    fun f ↦ CochainComplex.quasiIso_opEquivalence_functor_map_iff f

attribute [local instance] isLocalization_opQ

variable [HasDerivedCategory Cᵒᵖ]

/-- The duality `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)`, as the comparison of two localizations of
`CochainComplex 𝒜ᵒᵖ ℤ` at the quasi-isomorphisms: `opQ` and `Q`. -/
public noncomputable def derivedOpEquivalence :
    (DerivedCategory C)ᵒᵖ ≌ DerivedCategory Cᵒᵖ :=
  Localization.uniq opQ DerivedCategory.Q (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ))

/-- The comparison of `opQ` with `Q` along `derivedOpEquivalence`: a complex of `𝒜ᵒᵖ`, viewed in
`D(𝒜)ᵒᵖ` through `opQ` and then transported to `D(𝒜ᵒᵖ)`, is its own image under `Q`. -/
public noncomputable def opQCompDerivedOpEquivalenceFunctorIso :
    opQ ⋙ (derivedOpEquivalence (C := C)).functor ≅ DerivedCategory.Q :=
  Localization.compUniqFunctor _ _ _

/-- `(Q ⋙ H)ᵒᵖ ≅ Qᵒᵖ ⋙ Hᵒᵖ`, whiskered with the duality of complexes: the type has to be written
out for the reassociation to happen, exactly as for `shortComplexOpBridge`. -/
public noncomputable def opQHomologyBridge (m : ℤ) :
    (CochainComplex.opEquivalence C).inverse ⋙
        (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C (-m)).op ≅
      opQ ⋙ (DerivedCategory.homologyFunctor C (-m)).op :=
  Iso.refl _

/-- **The homology exchange, at the level of derived categories.** Under the duality
`D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)`, the homology of the transported object in degree `m` is the opposite of the
homology in degree `-m`, naturally.

Both sides are functors out of `D(𝒜)ᵒᵖ`, which is a localization of `CochainComplex 𝒜ᵒᵖ ℤ` at the
quasi-isomorphisms through `opQ`; so it is enough to compare their restrictions along `opQ`
(`Localization.liftNatIso`), and there the comparison is `CochainComplex.homologyOpNatIso'`
between the two factorizations of homology through complexes
(`DerivedCategory.homologyFunctorFactors`). -/
public noncomputable def derivedHomologyOpNatIso (m : ℤ) :
    (derivedOpEquivalence (C := C)).functor ⋙ DerivedCategory.homologyFunctor Cᵒᵖ m ≅
      (DerivedCategory.homologyFunctor C (-m)).op :=
  Localization.liftNatIso (opQ (C := C))
    (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ))
    (opQ ⋙ ((derivedOpEquivalence (C := C)).functor ⋙ DerivedCategory.homologyFunctor Cᵒᵖ m))
    (opQ ⋙ (DerivedCategory.homologyFunctor C (-m)).op) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (opQCompDerivedOpEquivalenceFunctorIso (C := C))
        (DerivedCategory.homologyFunctor Cᵒᵖ m) ≪≫
      DerivedCategory.homologyFunctorFactors Cᵒᵖ m ≪≫
      CochainComplex.homologyOpNatIso' m ≪≫
      Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).inverse
        (NatIso.op (DerivedCategory.homologyFunctorFactors C (-m))) ≪≫
      opQHomologyBridge m)

/-- `derivedHomologyOpNatIso` at an object, with the two degrees named by the relation `m + n = 0`
rather than by a negation, so that using it does not require rewriting with `neg_neg`. -/
public noncomputable def derivedHomologyOpObjIso (m n : ℤ) (hmn : m + n = 0)
    (X : DerivedCategory C) :
    (DerivedCategory.homologyFunctor Cᵒᵖ m).obj
        ((derivedOpEquivalence (C := C)).functor.obj (Opposite.op X)) ≅
      Opposite.op ((DerivedCategory.homologyFunctor C n).obj X) := by
  obtain rfl : n = -m := by omega
  exact (derivedHomologyOpNatIso m).app (Opposite.op X)

/-- **The bounds exchange, the other side.** The transported object is cohomologically `≤ -m`
exactly when the original is cohomologically `≥ m`. -/
public lemma isLE_derivedOpEquivalence_functor_obj_iff (X : DerivedCategory C) (m : ℤ) :
    ((derivedOpEquivalence (C := C)).functor.obj (Opposite.op X)).IsLE (-m) ↔ X.IsGE m := by
  rw [DerivedCategory.isLE_iff, DerivedCategory.isGE_iff]
  constructor
  · intro h i hi
    exact ((h (-i) (by omega)).of_iso (derivedHomologyOpObjIso (-i) i (by omega) X).symm).unop
  · intro h i hi
    exact ((h (-i) (by omega)).op).of_iso (derivedHomologyOpObjIso i (-i) (by omega) X)

end DerivedCategory

/-! ### Opposites of Kan extensions

The machinery relating a left Kan extension along `L` to a right Kan extension along `L.op`,
shared by the developments that read a derived functor on the opposite category. -/

namespace CategoryTheory.Functor

section Op

variable {C : Type u₁} {D : Type u₂} {H : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]

/-- The opposite of a counit `α : L ⋙ LF ⟶ F`, read as a unit `F.op ⟶ L.op ⋙ LF.op`. This is
`NatTrans.op α`; it is given a name because the unifier of `IsLeftKanExtension` does not see
through the definitional equality `(L ⋙ LF).op = L.op ⋙ LF.op` and a type ascription does not
help. -/
public def opCounit {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) :
    F.op ⟶ L.op ⋙ LF.op := NatTrans.op α

public lemma opCounit_app {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) (X : Cᵒᵖ) :
    (opCounit LF α).app X = (α.app X.unop).op := rfl

attribute [local simp] opCounit_app

/-- A unit `β : F.op ⟶ L.op ⋙ G` read as a counit `L ⋙ G.unop ⟶ F`. -/
public def unopUnit {L : C ⥤ D} {F : C ⥤ H} (G : Dᵒᵖ ⥤ Hᵒᵖ) (β : F.op ⟶ L.op ⋙ G) :
    L ⋙ G.unop ⟶ F :=
  NatTrans.removeOp (β ≫ whiskerLeft L.op G.unopOpIso.inv)

/-- If `(LF, α)` is a right Kan extension of `F` along `L`, then `(LF.op, opCounit LF α)` is a
left Kan extension of `F.op` along `L.op`. This is the converse of `isRightKanExtension_of_op`:
the universal property is read in the opposite categories, a terminal object of the category of
right extensions of `F` along `L` becoming an initial object of the category of left extensions
of `F.op` along `L.op`. -/
public lemma isLeftKanExtension_op {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    [LF.IsRightKanExtension α] : LF.op.IsLeftKanExtension (opCounit LF α) where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun e => StructuredArrow.homMk
      (NatTrans.op (LF.liftOfIsRightKanExtension α e.right.unop (unopUnit e.right e.hom)) ≫
        e.right.unopOpIso.hom) (by
        ext X
        have h := LF.liftOfIsRightKanExtension_fac_app α e.right.unop
          (unopUnit e.right e.hom) X.unop
        dsimp [unopUnit] at h ⊢
        simp only [unopOpIso_hom_app, unopOpIso_inv_app, Category.id_comp,
          unop_id] at h ⊢
        exact h))
    (fun e m => by
      ext1
      have hm := StructuredArrow.w m
      have key : NatTrans.removeOp (m.right ≫ e.right.unopOpIso.inv) =
          LF.liftOfIsRightKanExtension α e.right.unop (unopUnit e.right e.hom) := by
        refine LF.hom_ext_of_isRightKanExtension α _ _ ?_
        rw [LF.liftOfIsRightKanExtension_fac α _ _]
        ext x
        have h2 := NatTrans.congr_app hm (Opposite.op x)
        dsimp [unopUnit] at h2 ⊢
        simp only [unopOpIso_inv_app, unop_id, Category.id_comp] at h2 ⊢
        rw [← h2]
        exact rfl
      ext X
      have h3 := NatTrans.congr_app key X.unop
      dsimp at h3 ⊢
      simp only [unopOpIso_inv_app, unopOpIso_hom_app, unop_id, Category.id_comp] at h3 ⊢
      rw [← h3])⟩

end Op

end CategoryTheory.Functor

/-! ### Reading a derived functor on the opposite category

The comparison isomorphisms between the two dualities `K(A)ᵒᵖ ≌ K(Aᵒᵖ)` and `D(A)ᵒᵖ ≌ D(Aᵒᵖ)`,
and the transport of a left derived functor and its unit across them. -/

end
