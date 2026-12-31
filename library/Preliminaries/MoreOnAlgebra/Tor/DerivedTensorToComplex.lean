/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.MoreOnAlgebra.HomComplex.KoszulBraiding
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTotalComplex

/-!
# The map from the derived tensor product to the tensor product of complexes

For all complexes `K` and `L` of `R`-modules there is a natural map `K ⊗ᴸ L ⟶ K ⊗ L` in `D(R)`.  It
is an isomorphism if `L` is K-flat, and it is compatible with the associators and the symmetries:
the functor from complexes to `D(R)` is lax symmetric monoidal.

## Main definitions

* `CochainComplex.DerivedTensor.derivedTensorPair`: the derived tensor product as a functor on
  pairs.
* `CochainComplex.DerivedTensor.toTensorComplex`: the map `K ⊗ᴸ L ⟶ K ⊗ L`.

## Main results

* `CochainComplex.DerivedTensor.toTensorComplex_naturality`: it is natural.
* `CochainComplex.DerivedTensor.isIso_toTensorComplex`: it is an isomorphism if `L` is K-flat.
* `CochainComplex.DerivedTensor.derivedAssociatorIso_toTensorComplex`,
  `CochainComplex.DerivedTensor.braiding_toTensorComplex`: the compatibilities.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor DerivedCategory
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u w

namespace CochainComplex.DerivedTensor

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The derived tensor product of `D(R)`, as a functor on pairs.  It is an abbreviation, so that the
lemmas on `canonicalDerivedTensorProduct` apply. -/
abbrev derivedTensorPair : DerivedCat R × DerivedCat R ⥤ DerivedCat R :=
  uncurry.obj (canonicalDerivedTensorProduct R).tensor

variable {R}

section Pair

variable {X X' X'' Y Y' Y'' : DerivedCat R}

/-- The derived tensor product respects composition in both variables:
`(f ⊗ᴸ g) ≫ (f' ⊗ᴸ g') = (f ≫ f') ⊗ᴸ (g ≫ g')`. -/
@[reassoc]
lemma derivedTensorPair_map_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (derivedTensorPair R).map ((f, g) : (X, Y) ⟶ (X', Y')) ≫
        (derivedTensorPair R).map ((f', g') : (X', Y') ⟶ (X'', Y'')) =
      (derivedTensorPair R).map ((f ≫ f', g ≫ g') : (X, Y) ⟶ (X'', Y'')) :=
  ((derivedTensorPair R).map_comp ((f, g) : (X, Y) ⟶ (X', Y'))
    ((f', g') : (X', Y') ⟶ (X'', Y''))).symm

/-- For fixed `X` the derived tensor product respects composition in the second variable. -/
lemma derivedTensorPair_map_id_comp (X : DerivedCat R) (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (derivedTensorPair R).map ((𝟙 X, g ≫ g') : (X, Y) ⟶ (X, Y'')) =
      (derivedTensorPair R).map ((𝟙 X, g) : (X, Y) ⟶ (X, Y')) ≫
        (derivedTensorPair R).map ((𝟙 X, g') : (X, Y') ⟶ (X, Y'')) := by
  rw [derivedTensorPair_map_comp, Category.comp_id]

/-- For fixed `Y` the derived tensor product respects composition in the first variable. -/
lemma derivedTensorPair_map_comp_id (f : X ⟶ X') (f' : X' ⟶ X'') (Y : DerivedCat R) :
    (derivedTensorPair R).map ((f ≫ f', 𝟙 Y) : (X, Y) ⟶ (X'', Y)) =
      (derivedTensorPair R).map ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y)) ≫
        (derivedTensorPair R).map ((f', 𝟙 Y) : (X', Y) ⟶ (X'', Y)) := by
  rw [derivedTensorPair_map_comp, Category.comp_id]

/-- The derived tensor product of two identities is the identity. -/
lemma derivedTensorPair_map_id (X Y : DerivedCat R) :
    (derivedTensorPair R).map ((𝟙 X, 𝟙 Y) : (X, Y) ⟶ (X, Y)) = 𝟙 _ :=
  (derivedTensorPair R).map_id (X, Y)

/-- On `(f, 𝟙 Y)` the derived tensor product on pairs is the map of the bifunctor that `f` induces
at `Y`. -/
lemma derivedTensorPair_map_left (f : X ⟶ X') (Y : DerivedCat R) :
    (derivedTensorPair R).map ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y)) =
      ((canonicalDerivedTensorProduct R).tensor.map f).app Y := by
  simp

/-- On `(𝟙 X, g)` the derived tensor product on pairs is the map that the bifunctor at `X` assigns
to `g`. -/
lemma derivedTensorPair_map_right (X : DerivedCat R) (g : Y ⟶ Y') :
    (derivedTensorPair R).map ((𝟙 X, g) : (X, Y) ⟶ (X, Y')) =
      ((canonicalDerivedTensorProduct R).tensor.obj X).map g := by
  simp

/-- The derived tensor product is additive in the first variable:
`(f + g) ⊗ᴸ Y = f ⊗ᴸ Y + g ⊗ᴸ Y`. -/
lemma derivedTensorPair_map_add_left (f g : X ⟶ X') (Y : DerivedCat R) :
    (derivedTensorPair R).map ((f + g, 𝟙 Y) : (X, Y) ⟶ (X', Y)) =
      (derivedTensorPair R).map ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y)) +
        (derivedTensorPair R).map ((g, 𝟙 Y) : (X, Y) ⟶ (X', Y)) := by
  have : ((canonicalDerivedTensorProduct R).tensor.flip.obj Y).Additive :=
    Functor.additive_of_preserves_binary_products _
  rw [derivedTensorPair_map_left, derivedTensorPair_map_left, derivedTensorPair_map_left]
  exact ((canonicalDerivedTensorProduct R).tensor.flip.obj Y).map_add

instance isIso_derivedTensorPair_map (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso ((derivedTensorPair R).map ((f, g) : (X, Y) ⟶ (X', Y'))) :=
  inferInstanceAs (IsIso (_ ≫ _))

end Pair

variable {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ}

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
private lemma exists_kFlat_quasiIso (R : Type u) [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (f : P ⟶ K),
      KFlatBifunctor.KFlat (curriedTensor (ModuleCat.{u} R)) P ∧ QuasiIso f :=
  let ⟨P, f, hP, _, hf, _⟩ := KFlat.exists_kFlat_resolution.{u, u} K
  ⟨P, f, hP, hf⟩

-- The body depends on that of `canonicalSymmetricDerivedTensorProduct`.
/-- The natural map `K ⊗ᴸ L ⟶ K ⊗ L` in `D(R)`. -/
@[no_expose]
def toTensorComplex (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTensorPair R).obj (Q.obj K, Q.obj L) ⟶ Q.obj (K ⊗ L) :=
  ((derivedBifunctorCanonicalTensorIso R).inv.app (Q.obj K)).app (Q.obj L) ≫
    KFlatBifunctor.toTensor (curriedTensor (ModuleCat.{u} R))
      (exists_kFlat_quasiIso R) K L

/-- The map `K ⊗ᴸ L ⟶ K ⊗ L` is natural in both complexes. -/
@[reassoc]
theorem toTensorComplex_naturality (f : K ⟶ K') (g : L ⟶ L') :
    (derivedTensorPair R).map ((Q.map f, Q.map g) : (Q.obj K, Q.obj L) ⟶ (Q.obj K', Q.obj L')) ≫
        toTensorComplex K' L' =
      toTensorComplex K L ≫ Q.map (f ⊗ₘ g) := by
  let e := derivedBifunctorCanonicalTensorIso R
  have h₁ := NatTrans.congr_app (e.inv.naturality (Q.map f)) (Q.obj L)
  have h₂ := (e.inv.app (Q.obj K')).naturality (Q.map g)
  have h₃ := KFlatBifunctor.toTensor_naturality (curriedTensor (ModuleCat.{u} R))
    (exists_kFlat_quasiIso R) f g
  dsimp only [NatTrans.comp_app] at h₁
  have h₄ := congr(((e.inv.app (Q.obj K)).app (Q.obj L)) ≫ $h₃)
  rw [← Category.assoc, ← h₁, Category.assoc, ← Category.assoc ((e.inv.app _).app _), ← h₂,
    Category.assoc] at h₄
  exact (Category.assoc _ _ _).trans (h₄.trans (Category.assoc _ _ _).symm)

/-- On K-flat complexes `toTensorComplex` is the comparison. -/
theorem toTensorComplex_eq (hK : K.KFlat) (hL : L.KFlat) :
    toTensorComplex K L = ((canonicalDerivedTensorProduct R).comparison K L hK hL).hom := by
  rw [toTensorComplex,
    KFlatBifunctor.toTensor_eq_comparisonRight (curriedTensor (ModuleCat.{u} R)) _ K hL,
    ← derivedBifunctorCanonicalTensorIso_comparison K L hK hL]
  exact Iso.inv_hom_id_assoc
    (((derivedBifunctorCanonicalTensorIso R).app (Q.obj K)).app (Q.obj L)) _

/-- The map `K ⊗ᴸ L ⟶ K ⊗ L` is an isomorphism if `L` is K-flat. -/
theorem isIso_toTensorComplex (K : CochainComplex (ModuleCat.{u} R) ℤ) (hL : L.KFlat) :
    IsIso (toTensorComplex K L) := by
  rw [toTensorComplex,
    KFlatBifunctor.toTensor_eq_comparisonRight (curriedTensor (ModuleCat.{u} R)) _ K hL]
  exact inferInstanceAs (IsIso ((((derivedBifunctorCanonicalTensorIso R).symm.app _).app _) ≪≫
    KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL).hom)

private lemma exists_kFlat_iso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (f : P ⟶ K), P.KFlat ∧ IsIso (Q.map f) :=
  let ⟨P, f, hP, hf⟩ := exists_kFlat_quasiIso R K
  ⟨P, f, hP, (isIso_Q_map_iff_quasiIso _ _).2 hf⟩

/-- The associator of the derived tensor product, on pairs.  An abbreviation, so that the lemmas on
`derivedAssociatorIso` apply. -/
abbrev derivedTensorPairAssoc (X Y Z : DerivedCat R) :
    (derivedTensorPair R).obj ((derivedTensorPair R).obj (X, Y), Z) ≅
      (derivedTensorPair R).obj (X, (derivedTensorPair R).obj (Y, Z)) :=
  derivedAssociatorIso (canonicalDerivedTensorProduct R) X Y Z

/-- The associator of the derived tensor product is natural. -/
theorem derivedTensorPairAssoc_naturality {X X' Y Y' Z Z' : DerivedCat R} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    (derivedTensorPair R).map (((derivedTensorPair R).map ((f, g) : (X, Y) ⟶ (X', Y')), h) :
          ((derivedTensorPair R).obj (X, Y), Z) ⟶ ((derivedTensorPair R).obj (X', Y'), Z')) ≫
        (derivedTensorPairAssoc X' Y' Z').hom =
      (derivedTensorPairAssoc X Y Z).hom ≫
        (derivedTensorPair R).map ((f, (derivedTensorPair R).map ((g, h) : (Y, Z) ⟶ (Y', Z'))) :
          (X, (derivedTensorPair R).obj (Y, Z)) ⟶ (X', (derivedTensorPair R).obj (Y', Z'))) :=
  (Category.assoc _ _ _).trans
    (derivedAssociatorIso_naturality (canonicalDerivedTensorProduct R) f g h)

/-- The associators of the derived tensor product and of complexes agree. -/
@[reassoc]
theorem derivedAssociatorIso_toTensorComplex (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTensorPairAssoc (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫
        (derivedTensorPair R).map ((𝟙 _, toTensorComplex L M) :
          (Q.obj K, (derivedTensorPair R).obj (Q.obj L, Q.obj M)) ⟶ (Q.obj K, Q.obj (L ⊗ M))) ≫
        toTensorComplex K (L ⊗ M) =
      (derivedTensorPair R).map ((toTensorComplex K L, 𝟙 _) :
          ((derivedTensorPair R).obj (Q.obj K, Q.obj L), Q.obj M) ⟶ (Q.obj (K ⊗ L), Q.obj M)) ≫
        toTensorComplex (K ⊗ L) M ≫ Q.map (α_ K L M).hom := by
  obtain ⟨K', f, hK, _⟩ := exists_kFlat_iso K
  obtain ⟨L', g, hL, _⟩ := exists_kFlat_iso L
  obtain ⟨M', h, hM, _⟩ := exists_kFlat_iso M
  have H := derivedAssociatorIso_comparison (canonicalDerivedTensorProduct R) K' L' M' hK hL hM
  rw [← toTensorComplex_eq, ← toTensorComplex_eq, ← toTensorComplex_eq, ← toTensorComplex_eq,
    ← derivedTensorPair_map_left, ← derivedTensorPair_map_right] at H
  rw [← cancel_epi ((derivedTensorPair R).map
    (((derivedTensorPair R).map ((Q.map f, Q.map g) : (Q.obj K', Q.obj L') ⟶ (Q.obj K, Q.obj L)),
      Q.map h) : ((derivedTensorPair R).obj (Q.obj K', Q.obj L'), Q.obj M') ⟶
        ((derivedTensorPair R).obj (Q.obj K, Q.obj L), Q.obj M)))]
  rw [reassoc_of% derivedTensorPairAssoc_naturality, derivedTensorPair_map_comp_assoc,
    derivedTensorPair_map_comp_assoc, toTensorComplex_naturality, toTensorComplex_naturality,
    Category.comp_id, Category.comp_id]
  have e₁ := derivedTensorPair_map_comp (𝟙 (Q.obj K')) (Q.map f) (toTensorComplex L' M')
    (Q.map (g ⊗ₘ h))
  have e₂ := derivedTensorPair_map_comp (toTensorComplex K' L') (Q.map (f ⊗ₘ g)) (𝟙 (Q.obj M'))
    (Q.map h)
  rw [Category.id_comp] at e₁ e₂
  rw [← e₁, ← e₂, Category.assoc, Category.assoc, toTensorComplex_naturality,
    toTensorComplex_naturality_assoc, ← Functor.map_comp, associator_naturality, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Q.map (f ⊗ₘ g ⊗ₘ h)) ((Category.assoc _ _ _).trans H)).trans (by
      simp only [Category.assoc]; rfl)))

/-- The symmetry of the derived tensor product is natural in both variables. -/
theorem derivedTensorPair_braiding_naturality {X X' Y Y' : DerivedCat R} (f : X ⟶ X') (g : Y ⟶ Y') :
    (derivedTensorPair R).map ((f, g) : (X, Y) ⟶ (X', Y')) ≫
        (((derivedTensorProductKoszulBraiding R).iso.app X').app Y').hom =
      (((derivedTensorProductKoszulBraiding R).iso.app X).app Y).hom ≫
        (derivedTensorPair R).map ((g, f) : (Y, X) ⟶ (Y', X')) := by
  let β := (derivedTensorProductKoszulBraiding R).iso
  have h₁ := NatTrans.congr_app (β.hom.naturality f) Y
  have h₂ := (β.hom.app X').naturality g
  dsimp only [NatTrans.comp_app, flip_obj_map, flip_map_app, flip_obj_obj] at h₁ h₂
  simp only [uncurry_obj_map, Iso.app_hom]
  rw [Category.assoc, h₂, reassoc_of% h₁, NatTrans.naturality]

/-- The symmetries of the derived tensor product and of complexes agree. -/
@[reassoc]
theorem braiding_toTensorComplex (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (((derivedTensorProductKoszulBraiding R).iso.app (Q.obj K)).app (Q.obj L)).hom ≫
        toTensorComplex L K =
      toTensorComplex K L ≫ Q.map ((Koszul.koszulSymmetric R).braiding K L).hom := by
  obtain ⟨K', f, hK, _⟩ := exists_kFlat_iso K
  obtain ⟨L', g, hL, _⟩ := exists_kFlat_iso L
  have hβ := derivedTensorPair_braiding_naturality (Q.map f) (Q.map g)
  obtain ⟨s, hs, H⟩ := (derivedTensorProductKoszulBraiding R).isKoszul K' L' hK hL
  obtain rfl : s = ((Koszul.koszulSymmetric R).braiding K' L').hom := by
    ext n : 1
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
    exact (hs p q n hpq).trans (Koszul.koszulSymmetric_braiding_ιTensorObj R K' L' p q n hpq).symm
  rw [← toTensorComplex_eq hL hK, Iso.eq_inv_comp, ← toTensorComplex_eq hK hL] at H
  rw [← cancel_epi ((derivedTensorPair R).map ((Q.map f, Q.map g) :
      (Q.obj K', Q.obj L') ⟶ (Q.obj K, Q.obj L))), reassoc_of% hβ, toTensorComplex_naturality,
    toTensorComplex_naturality_assoc, Iso.app_hom, Iso.app_hom, ← reassoc_of% H,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun t ↦ _ ≫ Q.map t)
    (letI := Koszul.koszulSymmetric R; BraidedCategory.braiding_naturality f g).symm

end CochainComplex.DerivedTensor

end
