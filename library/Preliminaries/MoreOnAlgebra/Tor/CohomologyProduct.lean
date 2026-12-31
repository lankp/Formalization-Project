/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/Products.lean
StacksFrontier/Homology/Tor/ProductNaturality.lean
StacksFrontier/Homology/Tor/CrossProduct/DerivedProductAgreement.lean
StacksFrontier/Homology/Tor/CrossProduct/System.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.TensorComplex.CohomologyProduct
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle
public import Preliminaries.Tags.StacksAttribute
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Preliminaries.MoreOnAlgebra.KFlat.Resolution

/-!
# Products on the cohomology of a derived tensor product

For `K` and `L` in the derived category of a commutative ring `R`, the tensor product of cocycles
gives a map `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)`.

## Main definitions

* `RingTheory.TorProducts.cohomologyTensorProduct`: this map, with its value on K-flat complexes.

## Main results

* `RingTheory.TorProducts.cohomologyTensorProduct_naturality`: the map is natural in `K` and `L`.
* `RingTheory.TorProducts.isIso_cohomologyTensorProduct_map_iff`: the map is an isomorphism if and
  only if the product on K-flat representatives is.

## References

* [Stacks Project, Tag 068H](https://stacks.math.columbia.edu/tag/068H)
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CochainComplex.DerivedTensor
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

namespace RingTheory.TorProducts

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

/-- Tensor products of epimorphisms of modules are epimorphisms. -/
lemma epi_tensorHom {M N M' N' : ModuleCat.{u} R} (f : M ⟶ N) (g : M' ⟶ N') [Epi f] [Epi g] :
    Epi (f ⊗ₘ g) :=
  (ModuleCat.epi_iff_surjective _).mpr <| TensorProduct.map_surjective
    ((ModuleCat.epi_iff_surjective f).mp ‹_›) ((ModuleCat.epi_iff_surjective g).mp ‹_›)

/-- Tensoring with a module on the right preserves finite colimits. -/
local instance preservesFiniteColimits_curriedTensor_flip_obj (X : ModuleCat.{u} R) :
    PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).flip.obj X) :=
  preservesFiniteColimits_of_natIso (NatIso.ofComponents (fun Y ↦ β_ X Y) :
    (curriedTensor (ModuleCat.{u} R)).obj X ≅ (curriedTensor (ModuleCat.{u} R)).flip.obj X)

/-- A map `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` that sends the classes of cocycles to the class of their
tensor product. The second field determines the map. -/
structure CohomologyTensorProduct (K L : DerivedCat R) (i j : ℤ) where
  /-- the map on cohomology -/
  map : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K ⊗
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).obj L ⟶
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).obj
      (((canonicalDerivedTensorProductFunctor R).obj K).obj L)
  /-- for K-flat complexes `P` and `Q` with morphisms `P ⟶ K` and `Q ⟶ L` in the derived category,
  the map is the product on the cohomology of the complexes -/
  map_of_kFlat {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat) (hQ : Q.KFlat)
    (u : DerivedCategory.Q.obj P ⟶ K) (v : DerivedCategory.Q.obj Q ⟶ L) :
    (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).inv.app P ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map u) ⊗ₘ
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).inv.app Q ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map v)) ≫
        map =
      CochainComplex.tensorHomology P Q i j ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.app _ ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
            (((canonicalDerivedTensorProduct R).comparison P Q hP hQ).inv ≫
              ((canonicalDerivedTensorProductFunctor R).map u).app (DerivedCategory.Q.obj Q) ≫
                ((canonicalDerivedTensorProductFunctor R).obj K).map v)

/-- The derived tensor product of two morphisms. -/
private abbrev map₂ {K K' L L' : DerivedCat R} (u : K ⟶ K') (v : L ⟶ L') :
    ((canonicalDerivedTensorProductFunctor R).obj K).obj L ⟶
      ((canonicalDerivedTensorProductFunctor R).obj K').obj L' :=
  ((canonicalDerivedTensorProductFunctor R).map u).app L ≫
    ((canonicalDerivedTensorProductFunctor R).obj K').map v

private lemma map₂_comp {K K' K'' L L' L'' : DerivedCat R} (u : K ⟶ K') (u' : K' ⟶ K'') (v : L ⟶ L')
    (v' : L' ⟶ L'') : map₂ (u ≫ u') (v ≫ v') = map₂ u v ≫ map₂ u' v' := by
  simp [map₂]

/-- The cohomology of a complex is the cohomology of its image in the derived category. -/
private abbrev homologyIso (P : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    P.homology i ≅ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      (DerivedCategory.Q.obj P) :=
  ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app P).symm

private lemma homologyMap_homologyIso {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (f : P ⟶ Q)
    (i : ℤ) : HomologicalComplex.homologyMap f i ≫ (homologyIso Q i).hom =
      (homologyIso P i).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map (DerivedCategory.Q.map f) :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).inv.naturality f

private lemma tensorHomology_naturality {P P' Q Q' : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : P ⟶ P') (g : Q ⟶ Q') (i j : ℤ) :
    (HomologicalComplex.homologyMap f i ⊗ₘ HomologicalComplex.homologyMap g j) ≫
        CochainComplex.tensorHomology P' Q' i j =
      CochainComplex.tensorHomology P Q i j ≫
        HomologicalComplex.homologyMap (HomologicalComplex.tensorHom f g) (i + j) := by
  have := epi_tensorHom (P.homologyπ i) (Q.homologyπ j)
  have h : (HomologicalComplex.cyclesMap f i ⊗ₘ HomologicalComplex.cyclesMap g j) ≫
      CochainComplex.tensorCycles P' Q' i j = CochainComplex.tensorCycles P Q i j ≫
        HomologicalComplex.cyclesMap (HomologicalComplex.tensorHom f g) (i + j) := by
    have hι : HomologicalComplex.ιTensorObj P Q i j (i + j) rfl ≫
        (HomologicalComplex.tensorHom f g).f (i + j) =
          (f.f i ⊗ₘ g.f j) ≫ HomologicalComplex.ιTensorObj P' Q' i j (i + j) rfl :=
      (HomologicalComplex.ι_mapBifunctorMap ..).trans (by simp [tensorHom_def])
    rw [← cancel_mono ((HomologicalComplex.tensorObj P' Q').iCycles (i + j))]
    simp only [Category.assoc, CochainComplex.tensorCycles_i, HomologicalComplex.cyclesMap_i,
      tensorHom_comp_tensorHom_assoc]
    rw [reassoc_of% CochainComplex.tensorCycles_i P Q i j, hι, tensorHom_comp_tensorHom_assoc]
  rw [← cancel_epi (P.homologyπ i ⊗ₘ Q.homologyπ j), tensorHom_comp_tensorHom_assoc,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality,
    ← tensorHom_comp_tensorHom_assoc, CochainComplex.homologyπ_tensorHomology, reassoc_of% h,
    reassoc_of% CochainComplex.homologyπ_tensorHomology P Q i j,
    HomologicalComplex.homologyπ_naturality]

variable {P P' Q Q' : CochainComplex (ModuleCat.{u} R) ℤ} {K K' L L' : DerivedCat R}

private lemma comparison_inv_naturality (f : P ⟶ P') (g : Q ⟶ Q') (hP : P.KFlat) (hP' : P'.KFlat)
    (hQ : Q.KFlat) (hQ' : Q'.KFlat) :
    DerivedCategory.Q.map (HomologicalComplex.tensorHom f g) ≫
        ((canonicalDerivedTensorProduct R).comparison P' Q' hP' hQ').inv =
      ((canonicalDerivedTensorProduct R).comparison P Q hP hQ).inv ≫
        map₂ (DerivedCategory.Q.map f) (DerivedCategory.Q.map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Category.assoc]
  exact ((canonicalDerivedTensorProduct R).comparison_naturality f g hP hP' hQ hQ').symm

/-- The map `Hⁱ(P) ⊗ Hʲ(Q) ⟶ Hⁱ⁺ʲ(P ⊗ Q) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` for morphisms `P ⟶ K` and `Q ⟶ L` in the
derived category. -/
private def product (hP : P.KFlat) (hQ : Q.KFlat) (u : DerivedCategory.Q.obj P ⟶ K)
    (v : DerivedCategory.Q.obj Q ⟶ L) (i j : ℤ) :
    P.homology i ⊗ Q.homology j ⟶ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).obj
      (((canonicalDerivedTensorProductFunctor R).obj K).obj L) :=
  CochainComplex.tensorHomology P Q i j ≫
    (homologyIso (HomologicalComplex.tensorObj P Q) (i + j)).hom ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
        (((canonicalDerivedTensorProduct R).comparison P Q hP hQ).inv ≫ map₂ u v)

private lemma homologyMap_product (f : P ⟶ P') (g : Q ⟶ Q') (hP : P.KFlat) (hP' : P'.KFlat)
    (hQ : Q.KFlat) (hQ' : Q'.KFlat) (u : DerivedCategory.Q.obj P' ⟶ K)
    (v : DerivedCategory.Q.obj Q' ⟶ L) (i j : ℤ) :
    (HomologicalComplex.homologyMap f i ⊗ₘ HomologicalComplex.homologyMap g j) ≫
        product hP' hQ' u v i j =
      product hP hQ (DerivedCategory.Q.map f ≫ u) (DerivedCategory.Q.map g ≫ v) i j := by
  rw [product, product, reassoc_of% tensorHomology_naturality f g i j,
    reassoc_of% homologyMap_homologyIso (HomologicalComplex.tensorHom f g) (i + j),
    ← Functor.map_comp, reassoc_of% comparison_inv_naturality f g hP hP' hQ hQ', map₂_comp,
    Category.assoc]

/-- The classes of `P` and `Q` in the cohomology of `K` and `L`. -/
private def classes (u : DerivedCategory.Q.obj P ⟶ K) (v : DerivedCategory.Q.obj Q ⟶ L) (i j : ℤ) :
    P.homology i ⊗ Q.homology j ⟶ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K ⊗
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).obj L :=
  ((homologyIso P i).hom ≫ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map u) ⊗ₘ
    ((homologyIso Q j).hom ≫ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map v)

private lemma homologyMap_classes (f : P ⟶ P') (g : Q ⟶ Q') (u : DerivedCategory.Q.obj P' ⟶ K)
    (v : DerivedCategory.Q.obj Q' ⟶ L) (i j : ℤ) :
    (HomologicalComplex.homologyMap f i ⊗ₘ HomologicalComplex.homologyMap g j) ≫ classes u v i j =
      classes (DerivedCategory.Q.map f ≫ u) (DerivedCategory.Q.map g ≫ v) i j := by
  rw [classes, classes, tensorHom_comp_tensorHom, reassoc_of% homologyMap_homologyIso f i,
    reassoc_of% homologyMap_homologyIso g j, ← Functor.map_comp, ← Functor.map_comp]

/-- A morphism from a K-flat complex in the derived category comes from a morphism of complexes on a
K-flat resolution. -/
private lemma exists_kFlat_fac (u : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj Q) :
    ∃ (F : CochainComplex (ModuleCat.{u} R) ℤ) (_ : F.KFlat) (s : F ⟶ P) (_ : QuasiIso s)
      (f : F ⟶ Q), DerivedCategory.Q.map s ≫ u = DerivedCategory.Q.map f := by
  obtain ⟨X, s, hs, g, rfl⟩ := DerivedCategory.right_fac u
  obtain ⟨F, r, hF, -, hr, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} X
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hs
  exact ⟨F, hF, r ≫ s, inferInstance, r ≫ g, by simp⟩

private instance isIso_classes (e : DerivedCategory.Q.obj P ≅ K) (f : DerivedCategory.Q.obj Q ≅ L)
    (i j : ℤ) : IsIso (classes e.hom f.hom i j) := by
  unfold classes
  infer_instance

/-- The product computed on chosen K-flat complexes. -/
private def chosenProduct (K L : DerivedCat R) (i j : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K ⊗
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).obj L ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).obj
        (((canonicalDerivedTensorProductFunctor R).obj K).obj L) :=
  let hK := (CochainComplex.KFlat.exists_kFlat_representative.{u, u} K).choose_spec
  let hL := (CochainComplex.KFlat.exists_kFlat_representative.{u, u} L).choose_spec
  inv (classes hK.2.some.hom hL.2.some.hom i j) ≫ product hK.1 hL.1 hK.2.some.hom hL.2.some.hom i j

private lemma classes_chosenProduct (hP : P.KFlat) (hQ : Q.KFlat)
    (u : DerivedCategory.Q.obj P ⟶ K) (v : DerivedCategory.Q.obj Q ⟶ L) (i j : ℤ) :
    classes u v i j ≫ chosenProduct K L i j = product hP hQ u v i j := by
  let hK := (CochainComplex.KFlat.exists_kFlat_representative.{u, u} K).choose_spec
  let hL := (CochainComplex.KFlat.exists_kFlat_representative.{u, u} L).choose_spec
  obtain ⟨F, hF, s, hs, f, hf⟩ := exists_kFlat_fac (u ≫ hK.2.some.inv)
  obtain ⟨G, hG, t, ht, g, hg⟩ := exists_kFlat_fac (v ≫ hL.2.some.inv)
  rw [← Category.assoc, Iso.comp_inv_eq] at hf hg
  rw [← cancel_epi (HomologicalComplex.homologyMap s i ⊗ₘ HomologicalComplex.homologyMap t j),
    ← Category.assoc, homologyMap_classes, homologyMap_product s t hF hP hG hQ, hf, hg,
    ← homologyMap_classes, ← homologyMap_product f g hF hK.1 hG hL.1, Category.assoc,
    chosenProduct, IsIso.hom_inv_id_assoc]

/-- **Stacks 068H.** The map `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` that the tensor product of cocycles
gives. -/
@[stacks 068H]
def cohomologyTensorProduct (K L : DerivedCat R) (i j : ℤ) : CohomologyTensorProduct K L i j where
  map := chosenProduct K L i j
  map_of_kFlat hP hQ u v := classes_chosenProduct hP hQ u v i j

private lemma classes_cohomologyTensorProduct (hP : P.KFlat) (hQ : Q.KFlat)
    (u : DerivedCategory.Q.obj P ⟶ K) (v : DerivedCategory.Q.obj Q ⟶ L) (i j : ℤ) :
    classes u v i j ≫ (cohomologyTensorProduct K L i j).map = product hP hQ u v i j :=
  (cohomologyTensorProduct K L i j).map_of_kFlat hP hQ u v

/-- The map `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` is natural in `K` and `L`. -/
theorem cohomologyTensorProduct_naturality (u : K ⟶ K') (v : L ⟶ L') (i j : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map u ⊗ₘ
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map v) ≫
        (cohomologyTensorProduct K' L' i j).map =
      (cohomologyTensorProduct K L i j).map ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          (((canonicalDerivedTensorProductFunctor R).map u).app L ≫
            ((canonicalDerivedTensorProductFunctor R).obj K').map v) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative.{u, u} K
  obtain ⟨Q, hQ, ⟨f⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative.{u, u} L
  have h : classes e.hom f.hom i j ≫
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map u ⊗ₘ
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map v) =
          classes (e.hom ≫ u) (f.hom ≫ v) i j := by
    simp only [classes, tensorHom_comp_tensorHom, Category.assoc, Functor.map_comp]
  rw [← cancel_epi (classes e.hom f.hom i j), reassoc_of% h, classes_cohomologyTensorProduct hP hQ,
    reassoc_of% classes_cohomologyTensorProduct hP hQ, product, product, map₂_comp]
  simp only [Functor.map_comp, Category.assoc]

/-- For K-flat complexes `P` and `Q` that represent `K` and `L`, the map
`Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` is an isomorphism if and only if the product
`Hⁱ(P) ⊗ Hʲ(Q) ⟶ Hⁱ⁺ʲ(P ⊗ Q)` is. -/
theorem isIso_cohomologyTensorProduct_map_iff (hP : P.KFlat) (hQ : Q.KFlat)
    (e : DerivedCategory.Q.obj P ≅ K) (f : DerivedCategory.Q.obj Q ≅ L) (i j : ℤ) :
    IsIso (cohomologyTensorProduct K L i j).map ↔
      IsIso (CochainComplex.tensorHomology P Q i j) := by
  have : IsIso (map₂ e.hom f.hom) := inferInstance
  rw [← isIso_comp_left_iff (classes e.hom f.hom i j), classes_cohomologyTensorProduct hP hQ,
    product, isIso_comp_right_iff]

end RingTheory.TorProducts

end
