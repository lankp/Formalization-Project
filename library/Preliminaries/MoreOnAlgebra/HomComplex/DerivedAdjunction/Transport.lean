/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
StacksFrontier/Homology/HomComplex/DerivedAdjunctionTransport.lean
StacksFrontier/Homology/HomComplex/TransportHomEquivValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Construction

/-!
# Transport of derived Hom along an equivalence

`derivedHomAdjunction` is constructed for modules in the universe of the ring.  An additive
equivalence `D(R) ≌ D(S)` transports a tensor–Hom adjunction; along `D(ULift R) ≌ D(R)` this gives
one for `R`-modules in every larger universe.

## Main definitions

* `DCAG.DerivedHom.uliftDerivedEquivalence`: the equivalence `D(ULift R) ≌ D(R)`.
* `DCAG.DerivedHom.DerivedHomAdjunction.transport`: the transported adjunction.
* `DCAG.DerivedHom.derivedHomAdjunctionOverRing`: the tensor–Hom adjunction of `D(R)` for modules in
  a larger universe.

## Main results

* `DCAG.DerivedHom.DerivedHomAdjunction.transportHomEquiv_apply_functor_obj`: the transported
  bijection at transported objects.
* `DCAG.DerivedHom.derivedHomAdjunctionOverRing_homEquiv_symm_apply`: the bijection of
  `derivedHomAdjunctionOverRing` for a K-flat and a K-injective complex.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory

namespace DCAG.DerivedHom

universe u v t w w' u₁ u₂ v₁ v₂ w₁ w₂

section ULift

variable (R : Type u) [CommRing R]

/-- Modules over `ULift R` are modules over `R`. -/
def uliftModuleEquivalence : ModuleCat.{v} (ULift.{t} R) ≌ ModuleCat.{v} R :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv.symm

instance : (uliftModuleEquivalence.{u, v, t} R).functor.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars _).Additive

instance : (uliftModuleEquivalence.{u, v, t} R).inverse.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars _).Additive

variable [HasDerivedCategory.{w} (ModuleCat.{v} (ULift.{t} R))]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

/-- The equivalence `D(ULift R) ≌ D(R)`.  The two choices of derived categories are independent. -/
def uliftDerivedEquivalence :
    DerivedCategory (ModuleCat.{v} (ULift.{t} R)) ≌ DerivedCategory (ModuleCat.{v} R) :=
  CategoryTheory.Equivalence.mapDerivedCategory (uliftModuleEquivalence.{u, v, t} R)

instance : (uliftDerivedEquivalence.{u, v, t, w, w'} R).functor.Additive :=
  inferInstanceAs (uliftModuleEquivalence R).functor.mapDerivedCategory.Additive

instance : (uliftDerivedEquivalence.{u, v, t, w, w'} R).inverse.Additive :=
  inferInstanceAs (uliftModuleEquivalence R).inverse.mapDerivedCategory.Additive

end ULift

namespace DerivedHomAdjunction

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
  {S : Type u₂} [CommRing S] [HasDerivedCategory.{w₂} (ModuleCat.{v₂} S)]
  (d : DerivedHomAdjunction R)
  (e : DerivedCategory (ModuleCat.{v₁} R) ≌ DerivedCategory (ModuleCat.{v₂} S))
  [e.functor.Additive]

local instance : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive

/-- The tensor product `e (e⁻¹ K ⊗ᴸ e⁻¹ L)`.  An abbreviation, so that the lemmas on `d.tensor`
apply. -/
abbrev transportTensor :
    DerivedCategory (ModuleCat.{v₂} S) × DerivedCategory (ModuleCat.{v₂} S) ⥤
      DerivedCategory (ModuleCat.{v₂} S) := e.inverse.prod e.inverse ⋙ d.tensor ⋙ e.functor

/-- The internal Hom `e (RHom(e⁻¹ L, e⁻¹ M))`.  An abbreviation, so that the lemmas on `d.hom`
apply. -/
abbrev transportHom :
    (DerivedCategory (ModuleCat.{v₂} S))ᵒᵖ × DerivedCategory (ModuleCat.{v₂} S) ⥤
      DerivedCategory (ModuleCat.{v₂} S) := e.inverse.op.prod e.inverse ⋙ d.hom ⋙ e.functor

/-- The bijection `Hom(K, RHom(L, M)) ≅ Hom(K ⊗ᴸ L, M)` for the transported functors. -/
def transportHomEquiv (K L M : DerivedCategory (ModuleCat.{v₂} S)) :
    (K ⟶ (d.transportHom e).obj (Opposite.op L, M)) ≃+
      ((d.transportTensor e).obj (K, L) ⟶ M) :=
  (e.symm.toAdjunction.homAddEquiv K (d.hom.obj
    (Opposite.op (e.inverse.obj L), e.inverse.obj M))).symm.trans
      ((d.homEquiv (e.inverse.obj K) (e.inverse.obj L) (e.inverse.obj M)).trans
        (e.toAdjunction.homAddEquiv (d.tensor.obj (e.inverse.obj K, e.inverse.obj L)) M).symm)

/-- The transported bijection, by the counits of `e`. -/
theorem transportHomEquiv_apply (K L M : DerivedCategory (ModuleCat.{v₂} S))
    (u : K ⟶ (d.transportHom e).obj (Opposite.op L, M)) :
    d.transportHomEquiv e K L M u =
      e.functor.map (d.homEquiv (e.inverse.obj K) (e.inverse.obj L) (e.inverse.obj M)
          (e.inverse.map u ≫ e.symm.toAdjunction.counit.app
            (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M)))) ≫
        e.toAdjunction.counit.app M := by
  simp only [transportHomEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_symm_apply,
    Adjunction.homEquiv_counit, Equivalence.symm_functor]

/-- The transported bijection at a map that ends with a map in the image of `e`. -/
theorem transportHomEquiv_comp_functor_map (K L M : DerivedCategory (ModuleCat.{v₂} S))
    (Z : DerivedCategory (ModuleCat.{v₁} R)) (w : K ⟶ e.functor.obj Z)
    (x : Z ⟶ d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M)) :
    d.transportHomEquiv e K L M (w ≫ e.functor.map x) =
      e.functor.map
          (d.tensor.map (show (e.inverse.obj K, e.inverse.obj L) ⟶ (Z, e.inverse.obj L) from
              (e.inverse.map w ≫ e.symm.toAdjunction.counit.app Z, 𝟙 (e.inverse.obj L))) ≫
            d.homEquiv Z (e.inverse.obj L) (e.inverse.obj M) x) ≫
        e.toAdjunction.counit.app M := by
  rw [transportHomEquiv_apply, ← d.homEquiv_naturality_left, e.inverse.map_comp, Category.assoc,
    Category.assoc]
  exact congr(e.functor.map (d.homEquiv _ _ _ (e.inverse.map w ≫
    $(e.symm.toAdjunction.counit_naturality x))) ≫ _)

/-- The transported bijection at a map followed by the image under `e` of a map of internal Homs. -/
lemma transportHomEquiv_comp_map {K L L' M M' : DerivedCategory (ModuleCat.{v₂} S)}
    (a : K ⟶ (d.transportHom e).obj (Opposite.op L, M)) (g : e.inverse.obj L' ⟶ e.inverse.obj L)
    (h : e.inverse.obj M ⟶ e.inverse.obj M') :
    d.transportHomEquiv e K L' M' (a ≫ e.functor.map (d.hom.map
        (show (Opposite.op (e.inverse.obj L), e.inverse.obj M) ⟶
          (Opposite.op (e.inverse.obj L'), e.inverse.obj M') from (g.op, h)))) =
      e.functor.map (d.tensor.map
          (show (e.inverse.obj K, e.inverse.obj L') ⟶ (e.inverse.obj K, e.inverse.obj L) from
            (𝟙 _, g)) ≫
        d.homEquiv _ _ _ (e.inverse.map a ≫ e.symm.toAdjunction.counit.app
          (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))) ≫ h) ≫
        e.toAdjunction.counit.app M' := by
  rw [transportHomEquiv_apply, ← d.homEquiv_comp_hom_map, Category.id_comp, e.inverse.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (fun t ↦ e.functor.map (d.homEquiv _ _ _ (e.inverse.map a ≫ t)) ≫ _)
    (e.symm.toAdjunction.counit_naturality _)

/-- The associativity of the transported tensor product. -/
def transportTensorAssoc (K L M : DerivedCategory (ModuleCat.{v₂} S)) :
    (d.transportTensor e).obj ((d.transportTensor e).obj (K, L), M) ≅
      (d.transportTensor e).obj (K, (d.transportTensor e).obj (L, M)) :=
  e.functor.mapIso
    (d.tensor.mapIso ((e.unitIso.app _).symm.prod (Iso.refl _)) ≪≫
      d.tensorAssoc _ _ _ ≪≫
      d.tensor.mapIso ((Iso.refl _).prod (e.unitIso.app _)))

omit [e.functor.Additive] in
/-- The associativity of the transported tensor product is natural in all three variables. -/
lemma transportTensorAssoc_naturality {K K' L L' M M' : DerivedCategory (ModuleCat.{v₂} S)}
    (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    (d.transportTensor e).map ((d.transportTensor e).map (f, g), h) ≫
        (d.transportTensorAssoc e K' L' M').hom =
      (d.transportTensorAssoc e K L M).hom ≫
        (d.transportTensor e).map (f, (d.transportTensor e).map (g, h)) := by
  have hl := e.unitIso.inv.naturality (d.tensor.map (show (e.inverse.obj K, e.inverse.obj L) ⟶
    (e.inverse.obj K', e.inverse.obj L') from (e.inverse.map f, e.inverse.map g)))
  have hr := e.unitIso.hom.naturality (d.tensor.map (show (e.inverse.obj L, e.inverse.obj M) ⟶
    (e.inverse.obj L', e.inverse.obj M') from (e.inverse.map g, e.inverse.map h)))
  dsimp [transportTensorAssoc] at hl hr ⊢
  simp only [← e.functor.map_comp, Category.assoc, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.app_inv, Iso.app_hom]
  congr 1
  rw [d.tensor_map_comp_assoc, Category.comp_id, hl, ← Category.id_comp (e.inverse.map h),
    ← d.tensor_map_comp_assoc, d.tensorAssoc_naturality_assoc, d.tensor_map_comp, d.tensor_map_comp,
    Category.id_comp, Category.id_comp, Category.comp_id, hr]

/-- The tensor–Hom adjunction of `D(S)` that the equivalence `e : D(R) ≌ D(S)` transports from one
of `D(R)`. -/
def transport : DerivedHomAdjunction S where
  tensor := d.transportTensor e
  hom := d.transportHom e
  tensorAssoc := d.transportTensorAssoc e
  tensorSwap K L := e.functor.mapIso (d.tensorSwap (e.inverse.obj K) (e.inverse.obj L))
  tensorAssoc_naturality := d.transportTensorAssoc_naturality e
  tensorSwap_naturality f g := by
    refine (e.functor.map_comp _ _).symm.trans (Eq.trans ?_ (e.functor.map_comp _ _))
    exact congrArg e.functor.map (d.tensorSwap_naturality _ _)
  homEquiv := d.transportHomEquiv e
  homEquiv_naturality_left {K K' L M} f a := by
    rw [transportHomEquiv_apply, transportHomEquiv_apply, e.inverse.map_comp, Category.assoc,
      d.homEquiv_naturality_left, e.functor.map_comp, Category.assoc, ← e.inverse.map_id]
    rfl
  homEquiv_dinaturality {K L L' M} g a := by
    have h := d.transportHomEquiv_comp_map e a (e.inverse.map g) (𝟙 _)
    rw [Category.comp_id, e.functor.map_comp, Category.assoc, ← transportHomEquiv_apply,
      ← e.inverse.map_id, ← e.inverse.map_id] at h
    exact h
  homEquiv_naturality_right {K L M M'} g a := by
    have h := d.transportHomEquiv_comp_map e a (𝟙 _) (e.inverse.map g)
    rw [d.tensor_map_id, Category.id_comp, e.functor.map_comp, Category.assoc,
      ← e.inverse.map_id] at h
    refine h.trans ((congrArg (_ ≫ ·) (e.toAdjunction.counit_naturality g)).trans ?_)
    rw [← Category.assoc, ← transportHomEquiv_apply]

/-- `e` maps the tensor product to the transported one. -/
def transportTensorIso :
    e.functor.prod e.functor ⋙ (d.transport e).tensor ≅ d.tensor ⋙ e.functor :=
  isoWhiskerRight (NatIso.prod e.unitIso.symm e.unitIso.symm) (d.tensor ⋙ e.functor)

/-- `e` maps the internal Hom to the transported one. -/
def transportHomIso :
    e.functor.op.prod e.functor ⋙ (d.transport e).hom ≅ d.hom ⋙ e.functor :=
  isoWhiskerRight (NatIso.prod (NatIso.op e.unitIso) e.unitIso.symm) (d.hom ⋙ e.functor)

/-- The inverse of `transportHomIso` at `L` and `M` is the image under `e` of the map of internal
Homs given by the inverse unit of `e` at `L` and the unit at `M`. -/
theorem transportHomIso_app_inv (L M : DerivedCategory (ModuleCat.{v₁} R)) :
    ((d.transportHomIso e).app (Opposite.op L, M)).inv =
      e.functor.map (d.hom.map (show (Opposite.op L, M) ⟶
        (Opposite.op (e.inverse.obj (e.functor.obj L)), e.inverse.obj (e.functor.obj M)) from
        ((e.unitIso.inv.app L).op, e.unit.app M))) := rfl

/-- The transported bijection at `e K`, `e L` and `e M` is the image of the original one. -/
theorem transportHomEquiv_apply_functor_obj (K L M : DerivedCategory (ModuleCat.{v₁} R))
    (a : K ⟶ d.hom.obj (Opposite.op L, M)) :
    d.transportHomEquiv e (e.functor.obj K) (e.functor.obj L) (e.functor.obj M)
        (e.functor.map a ≫ ((d.transportHomIso e).app (Opposite.op L, M)).inv) =
      ((d.transportTensorIso e).app (K, L)).hom ≫ e.functor.map (d.homEquiv K L M a) := by
  let x : (Opposite.op L, M) ⟶
    (Opposite.op (e.inverse.obj (e.functor.obj L)), e.inverse.obj (e.functor.obj M)) :=
    ((e.unitIso.inv.app L).op, e.unit.app M)
  have h₁ : e.inverse.map (e.functor.map (a ≫ d.hom.map x)) ≫ e.symm.toAdjunction.counit.app _ =
      e.unitIso.inv.app K ≫ a ≫ d.hom.map x := e.unitIso.inv.naturality _
  refine (congrArg (d.transportHomEquiv e _ _ _) (e.functor.map_comp a (d.hom.map x)).symm).trans
    ((d.transportHomEquiv_apply e _ _ _ _).trans ?_)
  refine (congrArg (fun t ↦ e.functor.map (d.homEquiv _ _ _ t) ≫ _) h₁).trans ?_
  rw [d.homEquiv_comp_hom_map, e.functor.map_comp, e.functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (e.functor_unit_comp M)).trans (Category.comp_id _))

/-- The inverse of the transported bijection at `e K`, `e L` and `e M`. -/
theorem transportHomEquiv_symm_apply_functor_obj (K L M : DerivedCategory (ModuleCat.{v₁} R))
    (g : d.tensor.obj (K, L) ⟶ M) :
    (d.transportHomEquiv e (e.functor.obj K) (e.functor.obj L) (e.functor.obj M)).symm
        (((d.transportTensorIso e).app (K, L)).hom ≫ e.functor.map g) =
      e.functor.map ((d.homEquiv K L M).symm g) ≫
        ((d.transportHomIso e).app (Opposite.op L, M)).inv := by
  refine (AddEquiv.symm_apply_eq _).mpr
    (Eq.trans ?_ (d.transportHomEquiv_apply_functor_obj e K L M _).symm)
  exact congrArg (fun t ↦ _ ≫ e.functor.map t) (AddEquiv.apply_symm_apply _ _).symm

end DerivedHomAdjunction

attribute [local instance] HasDerivedCategory.standard

section OverRing

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- The tensor–Hom adjunction of `D(R)` for modules in a universe that contains that of `R`,
transported from `D(ULift R)`. -/
def derivedHomAdjunctionOverRing : DerivedHomAdjunction (R := R) :=
  (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)).toDerivedHomAdjunction.transport
    (uliftDerivedEquivalence.{u, max u v, v, max u v + 1, w} R)

/-- The equivalence `D(ULift R) ≌ D(R)` in `derivedHomAdjunctionOverRing`.  An abbreviation, so that
the lemmas on `uliftDerivedEquivalence` apply. -/
abbrev derivedScalarEquivalence :
    DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)) ≌
      DerivedCategory (ModuleCat.{max u v} R) :=
  uliftDerivedEquivalence.{u, max u v, v, max u v + 1, w} R

/-- The derived tensor products over `ULift R` and over `R` agree. -/
def derivedTensorULiftIso :
    (derivedScalarEquivalence R).functor.prod (derivedScalarEquivalence R).functor ⋙
      (derivedHomAdjunctionOverRing.{u, v, w} R).tensor ≅
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)).tensor ⋙
      (derivedScalarEquivalence R).functor :=
  (derivedHomAdjunctionULift (R := R)).toDerivedHomAdjunction.transportTensorIso
    (derivedScalarEquivalence R)

/-- The derived Homs over `ULift R` and over `R` agree. -/
def derivedHomULiftIso :
    (derivedScalarEquivalence R).functor.op.prod (derivedScalarEquivalence R).functor ⋙
      (derivedHomAdjunctionOverRing.{u, v, w} R).hom ≅
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)).hom ⋙
      (derivedScalarEquivalence R).functor :=
  (derivedHomAdjunctionULift (R := R)).toDerivedHomAdjunction.transportHomIso
    (derivedScalarEquivalence R)

/-- The derived tensor product over `R` of a complex and a K-flat complex. -/
def derivedTensorModelIso (K L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    (hL : L.KFlat) :
    (derivedHomAdjunctionOverRing R).tensor.obj
      ((derivedScalarEquivalence R).functor.obj (DerivedCategory.Q.obj K),
        (derivedScalarEquivalence R).functor.obj (DerivedCategory.Q.obj L)) ≅
      (derivedScalarEquivalence R).functor.obj (DerivedCategory.Q.obj (K ⊗ L)) :=
  (derivedTensorULiftIso R).app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≪≫
    (derivedScalarEquivalence R).functor.mapIso
      ((derivedHomAdjunctionULift (R := R)).tensorIso K L hL)

/-- The derived Hom over `R` of a complex into a K-injective complex. -/
def derivedHomModelIso (L I : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    [I.IsKInjective] :
    (derivedHomAdjunctionOverRing R).hom.obj
      (Opposite.op ((derivedScalarEquivalence R).functor.obj (DerivedCategory.Q.obj L)),
        (derivedScalarEquivalence R).functor.obj (DerivedCategory.Q.obj I)) ≅
      (derivedScalarEquivalence R).functor.obj
        (DerivedCategory.Q.obj (CochainComplex.HomComplexR (ULift.{v} R) L I)) :=
  (derivedHomULiftIso R).app (Opposite.op (DerivedCategory.Q.obj L), DerivedCategory.Q.obj I) ≪≫
    (derivedScalarEquivalence R).functor.mapIso
      ((derivedHomAdjunctionULift (R := R)).homIso L I)

end OverRing

/-- For a K-flat complex `L` and a K-injective complex `I`, the map `K ⟶ RHom(L, I)` that
corresponds to `h : K ⊗ L ⟶ I` is that of the map of complexes `K ⟶ Hom^•(L, I)`. -/
theorem derivedHomAdjunctionOverRing_homEquiv_symm_apply {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]
    (K L I : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) (hL : L.KFlat)
    [I.IsKInjective] (h : K ⊗ L ⟶ I) :
    ((derivedHomAdjunctionOverRing.{u, v, w} R).homEquiv
        ((derivedScalarEquivalence.{u, v, w} R).functor.obj (DerivedCategory.Q.obj K))
        ((derivedScalarEquivalence.{u, v, w} R).functor.obj (DerivedCategory.Q.obj L))
        ((derivedScalarEquivalence.{u, v, w} R).functor.obj (DerivedCategory.Q.obj I))).symm
        ((derivedTensorModelIso.{u, v, w} R K L hL).hom ≫
          (derivedScalarEquivalence.{u, v, w} R).functor.map (DerivedCategory.Q.map h)) =
      (derivedScalarEquivalence.{u, v, w} R).functor.map (DerivedCategory.Q.map
          (DCAG.HomComplex.TensorHomMap.Phi (ULift.{v} R) K L ≫
            DCAG.HomComplex.TensorHomMap.postcomp (ULift.{v} R) L (K ⊗ L) I h)) ≫
        (derivedHomModelIso.{u, v, w} R L I).inv := by
  let d := derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)
  let e := derivedScalarEquivalence.{u, v, w} R
  have h₁ := d.toDerivedHomAdjunction.transportHomEquiv_symm_apply_functor_obj e _ _ _
    ((d.tensorIso K L hL).hom ≫ DerivedCategory.Q.map h)
  have h₂ := (congrArg e.functor.map (d.homEquiv_symm_map_eq K L I hL h)).trans
    (e.functor.map_comp _ _)
  rw [e.functor.map_comp] at h₁
  refine (congrArg _ (Category.assoc _ _ _)).trans (h₁.trans ?_)
  exact (congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)

end DCAG.DerivedHom

end
