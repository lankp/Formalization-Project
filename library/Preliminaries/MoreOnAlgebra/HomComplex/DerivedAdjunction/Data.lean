/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Functor.TensorComparison
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation
public import Preliminaries.MoreOnAlgebra.HomComplex.Linear
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution

/-!
# Tensor–Hom adjunctions and complexes

A tensor–Hom adjunction on `D(R)` is computed by complexes if `K ⊗ᴸ L` is the total tensor product
for K-flat `L`, and `RHom(L, I)` is the Hom complex for K-injective `I`.

## Main definitions

* `DCAG.DerivedHom.Model.homComplexFunctor`: the Hom complex as a functor of both variables.
* `DCAG.DerivedHom.DerivedHomData`: a tensor–Hom adjunction with its comparisons with complexes.
* `DCAG.DerivedHom.DerivedHomData.tensorIso`, `DCAG.DerivedHom.DerivedHomData.homIso`: the
  comparisons.
* `DCAG.DerivedHom.DerivedHomData.tensorUnitLeft`: the left unitor `R ⊗ᴸ K ≅ K`.
* `DCAG.DerivedHom.DerivedHomData.homZeroEquiv`: the bijection `Hom(R, RHom(K, M)) ≅ Hom(K, M)`.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory CochainComplex
open DCAG.HomComplex.TensorHomMap (precomp postcomp Phi)

universe u w

namespace DCAG.DerivedHom

namespace Model

variable (R : Type u) [CommRing R]

/-- The complexes of `R`-modules.  It is an abbreviation of a long type. -/
abbrev Complex := CochainComplex (ModuleCat.{u} R) ℤ

/-- The K-flat complexes, as an abbreviation of a predicate. -/
abbrev KFlatComplexes : ObjectProperty (Complex R) := fun K ↦ K.KFlat

/-- The K-injective complexes, as an abbreviation of a predicate. -/
abbrev KInjectiveComplexes : ObjectProperty (Complex R) := fun K ↦ K.IsKInjective

/-- The Hom complex as a functor, contravariant in the first variable. -/
def homComplexFunctor : (Complex R)ᵒᵖ × Complex R ⥤ Complex R where
  obj X := HomComplexR R X.1.unop X.2
  map {X Y} f := precomp R Y.1.unop X.1.unop X.2 f.1.unop ≫ postcomp R Y.1.unop X.2 Y.2 f.2
  map_id X := by simp
  map_comp {X Y Z} f g := by
    simp only [prod_comp, unop_comp, HomComplex.TensorHomMap.precomp_comp,
      HomComplex.TensorHomMap.postcomp_comp, Category.assoc,
      ScalarTransport.postcomp_precomp_assoc]

/-- The symmetry of the total tensor product, with its signs. -/
def complexSwap (K L : Complex R) : K ⊗ L ≅ L ⊗ K := by
  letI := CochainComplex.Koszul.koszulSymmetric R
  exact β_ K L

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The total tensor product `K ⊗ L` with K-flat `L`, in the derived category.  An abbreviation, so
that the lemmas on composite functors apply. -/
abbrev tensorToDerived := ((𝟭 (Complex R)).prod (KFlatComplexes R).ι) ⋙
  tensor (Complex R) ⋙ DerivedCategory.Q

/-- The pairs of a complex and a K-flat complex, in the derived category.  An abbreviation, so that
the lemmas on composite functors apply. -/
abbrev tensorSource := (DerivedCategory.Q (C := ModuleCat.{u} R)).prod
  ((KFlatComplexes R).ι ⋙ DerivedCategory.Q)

/-- The Hom complex `Hom^•(L, I)` with K-injective `I`, in the derived category.  An abbreviation,
so that the lemmas on composite functors apply. -/
abbrev homToDerived := ((𝟭 (Complex R)ᵒᵖ).prod (KInjectiveComplexes R).ι) ⋙
  homComplexFunctor R ⋙ DerivedCategory.Q

/-- The pairs of a complex and a K-injective complex, in the derived category.  An abbreviation, so
that the lemmas on composite functors apply. -/
abbrev homSource := (DerivedCategory.Q (C := ModuleCat.{u} R)).op.prod
  ((KInjectiveComplexes R).ι ⋙ DerivedCategory.Q)

end Model

/-- A tensor–Hom adjunction on `D(R)` with its comparisons with complexes: `K ⊗ᴸ L` is the total
tensor product for K-flat `L`, and `RHom(L, I)` is the Hom complex for K-injective `I`. -/
structure DerivedHomData (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] extends DerivedHomAdjunction R where
  /-- `K ⊗ᴸ L ≅ K ⊗ L` for K-flat `L`. -/
  tensorComparison : Model.tensorSource R ⋙ tensor ≅ Model.tensorToDerived R
  /-- `RHom(L, I) ≅ Hom^•(L, I)` for K-injective `I`. -/
  homComparison : Model.homSource R ⋙ hom ≅ Model.homToDerived R
  /-- The symmetry is that of complexes, with its signs. -/
  tensorSwap_comparison (K L : CochainComplex (ModuleCat R) ℤ)
      (hK : K.KFlat) (hL : L.KFlat) :
    (tensorSwap (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)).hom ≫
      (tensorComparison.app (L, ⟨K, hK⟩)).hom =
      (tensorComparison.app (K, ⟨L, hL⟩)).hom ≫
        DerivedCategory.Q.map (Model.complexSwap R K L).hom
  /-- For K-flat `L` and K-injective `I`, the bijection is that of complexes. -/
  homEquiv_symm_map_eq (K L I : CochainComplex (ModuleCat R) ℤ) (hL : L.KFlat)
      [I.IsKInjective] (h : K ⊗ L ⟶ I) :
    (homEquiv (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
        (DerivedCategory.Q.obj I)).symm
        ((tensorComparison.app (K, ⟨L, hL⟩)).hom ≫ DerivedCategory.Q.map h) =
      DerivedCategory.Q.map
          (Phi R K L ≫ postcomp R L (K ⊗ L) I h) ≫
        (homComparison.app (Opposite.op L, ⟨I, inferInstance⟩)).inv
  /-- For K-flat `K` and K-injective `L` and `M`, the map `internalCurryMor` is the map
  `chainEvaluation` of complexes. -/
  internalCurryMor_comparison
      (K L M : CochainComplex (ModuleCat R) ℤ) (hK : K.KFlat)
      [L.IsKInjective] [M.IsKInjective] :
    toDerivedHomAdjunction.internalCurryMor (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M) =
      tensor.map ((homComparison.app (Opposite.op L, ⟨M, inferInstance⟩)).hom, 𝟙
        (DerivedCategory.Q.obj K)) ≫
        (tensorComparison.app (CochainComplex.HomComplexR R L M, ⟨K, hK⟩)).hom ≫
        DerivedCategory.Q.map
          (DCAG.HomComplex.chainEvaluation K L M) ≫
        (homComparison.app (Opposite.op (CochainComplex.HomComplexR R K L), ⟨M,
          inferInstance⟩)).inv ≫
        hom.map (show
          (Opposite.op (DerivedCategory.Q.obj (CochainComplex.HomComplexR R K L)),
            DerivedCategory.Q.obj M) ⟶
          (Opposite.op (hom.obj (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj L)),
            DerivedCategory.Q.obj M) from
          ((homComparison.app (Opposite.op K, ⟨L, inferInstance⟩)).hom.op,
            𝟙 (DerivedCategory.Q.obj M)))

namespace DerivedHomData

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] (d : DerivedHomData R)

/-- `K ⊗ᴸ L ≅ K ⊗ L` for a K-flat complex `L`. -/
def tensorIso (K L : Model.Complex R) (hL : L.KFlat) :
    d.tensor.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L) := d.tensorComparison.app (K, ⟨L, hL⟩)

/-- `RHom(L, I) ≅ Hom^•(L, I)` for a K-injective complex `I`. -/
def homIso (L I : Model.Complex R) [I.IsKInjective] :
    d.hom.obj (Opposite.op (DerivedCategory.Q.obj L), DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (CochainComplex.HomComplexR R L I) :=
  d.homComparison.app (Opposite.op L, ⟨I, inferInstance⟩)

/-- `tensorIso` is natural in both complexes. -/
theorem tensorIso_naturality {K K' L L' : Model.Complex R} (f : K ⟶ K') (g : L ⟶ L')
    (hL : L.KFlat) (hL' : L'.KFlat) :
    d.tensor.map (DerivedCategory.Q.map f, DerivedCategory.Q.map g) ≫
      (d.tensorIso K' L' hL').hom =
      (d.tensorIso K L hL).hom ≫ DerivedCategory.Q.map (f ⊗ₘ g) :=
  d.tensorComparison.hom.naturality
    (show (K, ⟨L, hL⟩) ⟶ (K', ⟨L', hL'⟩) from (f, ⟨g⟩))

/-- `homIso` is natural in both complexes. -/
@[reassoc] theorem homIso_naturality {L L' I I' : Model.Complex R}
    [I.IsKInjective] [I'.IsKInjective] (f : L' ⟶ L) (g : I ⟶ I') :
    d.hom.map ((DerivedCategory.Q.map f).op, DerivedCategory.Q.map g) ≫
      (d.homIso L' I').hom =
      (d.homIso L I).hom ≫ DerivedCategory.Q.map
        (precomp R L' L I f ≫ postcomp R L' I I' g) :=
  d.homComparison.hom.naturality
    (show (Opposite.op L, ⟨I, inferInstance⟩) ⟶
      (Opposite.op L', ⟨I', inferInstance⟩) from (f.op, ⟨g⟩))

/-- The functor `- ⊗ᴸ R`.  An abbreviation, so that the lemmas on `d.tensor` apply. -/
abbrev tensorRightUnit : DerivedCategory (ModuleCat.{u} R) ⥤
    DerivedCategory (ModuleCat.{u} R) :=
  (curry.obj d.tensor).flip.obj (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)))

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The unit complex `R` is K-flat. -/
lemma unit_kFlat : (𝟙_ (Model.Complex R)).KFlat := by
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso (ρ_ M).symm hM

/-- `tensorIso` for the unit complex. -/
def tensorRightUnitComparison :
    DerivedCategory.Q ⋙ d.tensorRightUnit ≅
      tensorRight (𝟙_ (Model.Complex R)) ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun K ↦ d.tensorIso K _ (unit_kFlat (R := R))) (by
    intro K L f
    simpa using d.tensorIso_naturality f (𝟙 (𝟙_ (Model.Complex R)))
      (unit_kFlat (R := R)) (unit_kFlat (R := R)))

/-- The right unitor `K ⊗ᴸ R ≅ K`, from that of complexes. -/
def tensorRightUnitor : d.tensorRightUnit ≅ 𝟭 _ := by
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
      (tensorRight (𝟙_ (Model.Complex R)) ⋙ DerivedCategory.Q) d.tensorRightUnit :=
    ⟨d.tensorRightUnitComparison⟩
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    (tensorRight (𝟙_ (Model.Complex R)) ⋙ DerivedCategory.Q) DerivedCategory.Q
    d.tensorRightUnit (𝟭 _)
    (isoWhiskerRight (rightUnitorNatIso (Model.Complex R)) DerivedCategory.Q)

/-- The right unitor is that of complexes. -/
theorem tensorRightUnitor_comparison (K : Model.Complex R) :
    (d.tensorRightUnitor.app (DerivedCategory.Q.obj K)).hom =
      (d.tensorIso K _ (unit_kFlat (R := R))).hom ≫ DerivedCategory.Q.map (ρ_ K).hom := by
  simp [tensorRightUnitor, Localization.liftNatIso, Localization.liftNatTrans_app,
    tensorRightUnitComparison]

/-- The left unitor `R ⊗ᴸ K ≅ K`, from the symmetry and the right unitor. -/
def tensorUnitLeft (K : DerivedCategory (ModuleCat.{u} R)) :
    d.tensor.obj (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)), K) ≅ K :=
  d.tensorSwap _ K ≪≫ d.tensorRightUnitor.app K

/-- The left unitor is natural. -/
theorem tensorUnitLeft_naturality {K K' : DerivedCategory (ModuleCat.{u} R)}
    (f : K ⟶ K') :
    d.tensor.map (𝟙 (DerivedCategory.Q.obj (𝟙_ (Model.Complex R))), f) ≫
      (d.tensorUnitLeft K').hom = (d.tensorUnitLeft K).hom ≫ f := by
  dsimp only [tensorUnitLeft, Iso.trans_hom]
  rw [← Category.assoc, d.tensorSwap_naturality, Category.assoc]
  simpa [tensorRightUnit, Category.assoc] using congrArg ((d.tensorSwap _ K).hom ≫ ·)
    (d.tensorRightUnitor.hom.naturality f)

/-- The left unitor is that of complexes for a K-flat complex. -/
theorem tensorUnitLeft_comparison (K : Model.Complex R) (hK : K.KFlat) :
    (d.tensorIso (𝟙_ (Model.Complex R)) K hK).hom ≫
      DerivedCategory.Q.map (λ_ K).hom = (d.tensorUnitLeft (DerivedCategory.Q.obj K)).hom := by
  dsimp only [tensorUnitLeft, Iso.trans_hom]
  rw [d.tensorRightUnitor_comparison]
  dsimp only [tensorIso]
  rw [← Category.assoc, d.tensorSwap_comparison _ K (unit_kFlat (R := R)) hK]
  rw [Category.assoc, ← Functor.map_comp]
  congr 2
  let := CochainComplex.Koszul.koszulSymmetric R
  exact (braiding_rightUnitor K).symm

/-- The bijection `Hom(R, RHom(K, M)) ≅ Hom(K, M)`. -/
def homZeroEquiv (K M : DerivedCategory (ModuleCat R)) :
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)) ⟶
      d.hom.obj (Opposite.op K, M)) ≃+ (K ⟶ M) where
  toFun a := (d.tensorUnitLeft K).inv ≫ d.homEquiv _ K M a
  invFun a := (d.homEquiv _ K M).symm ((d.tensorUnitLeft K).hom ≫ a)
  left_inv a := by simp
  right_inv a := by simp
  map_add' a b := by simp [Preadditive.comp_add]

/-- For K-flat `L` and K-injective `I`, `homZeroEquiv` is the bijection of complexes. -/
theorem homZeroEquiv_symm_map (L I : Model.Complex R) (hL : L.KFlat)
    [I.IsKInjective] (f : L ⟶ I) :
    (d.homZeroEquiv (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj I)).symm
        (DerivedCategory.Q.map f) =
      DerivedCategory.Q.map
        (Phi R (𝟙_ (Model.Complex R)) L ≫
          postcomp R L ((𝟙_ (Model.Complex R)) ⊗ L) I ((λ_ L).hom ≫ f)) ≫
        (d.homIso L I).inv := by
  change (d.homEquiv _ _ _).symm
    ((d.tensorUnitLeft (DerivedCategory.Q.obj L)).hom ≫ DerivedCategory.Q.map f) = _
  rw [← d.tensorUnitLeft_comparison L hL, Category.assoc, ← Functor.map_comp]
  exact d.homEquiv_symm_map_eq _ L I hL ((λ_ L).hom ≫ f)

end DerivedHomData

end DCAG.DerivedHom

end
