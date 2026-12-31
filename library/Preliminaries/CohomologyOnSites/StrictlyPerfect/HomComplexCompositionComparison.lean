/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexCompositionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The comparison with the derived internal Hom and the compositions

Let `(C, O)` be a ringed site and `K`, `L`, `M` complexes of `O`-modules. The comparison
`Q(SheafHom(K, L)) ⟶ RSheafHom(K, L)` sends the composition of internal Hom complexes (Tag 0A91) to
the composition of derived internal Homs (Tag 0A98).

If `L` and `M` are K-injective, then this is the definition of the derived composition. The general
case follows by K-injective resolutions, first of `L` and then of `M`.

## Main results

* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_composition`

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A95](https://stacks.math.columbia.edu/tag/0A95)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

section Comparison

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
  (Hd : DerivedInternalHom.{u, d} X)

/-- The comparison is natural in the target. -/
lemma strictlyPerfectHomComparison_naturality_target
    (E F F' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (g : F ⟶ F') :
    DerivedCategory.Q.map (homMap X (𝟙 E) g) ≫ strictlyPerfectHomComparison X Hd E F' =
      strictlyPerfectHomComparison X Hd E F ≫
        (Hd.hom.obj (op (DerivedCategory.Q.obj E))).map (DerivedCategory.Q.map g) := by
  have h := strictlyPerfectHomComparison_naturality X Hd E E F F' (𝟙 E) g
  simp only [CategoryTheory.Functor.map_id, op_id, NatTrans.id_app, Category.id_comp] at h
  exact h

/-- The comparison is natural in the source. -/
lemma strictlyPerfectHomComparison_naturality_source
    (E E' F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (e : E' ⟶ E) :
    DerivedCategory.Q.map (homMap X e (𝟙 F)) ≫ strictlyPerfectHomComparison X Hd E' F =
      strictlyPerfectHomComparison X Hd E F ≫
        (Hd.hom.map (DerivedCategory.Q.map e).op).app (DerivedCategory.Q.obj F) := by
  have h := strictlyPerfectHomComparison_naturality X Hd E E' F F e (𝟙 F)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

end Comparison

/-- A complex has a quasi-isomorphism to its K-injective resolution. -/
private theorem exists_quasiIso_to_kInjectiveResolution
    [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ∃ j : K ⟶ (kInjectiveResolution X).obj K, QuasiIso j :=
  ⟨(kInjectiveAugmentation X).app K, inferInstance⟩

variable
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (ringSheaf X.O))]
  (T : DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X)

section Splittings

variable {A A' A'' B B' B'' :
  DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}

/-- A composite in the left factor of the derived tensor product. -/
lemma derivedTensorMap_split_left (a : A ⟶ A') (a' : A' ⟶ A'') (b : B ⟶ B') :
    derivedTensorMap X T (a ≫ a') b =
      derivedTensorMap X T a (𝟙 B) ≫ derivedTensorMap X T a' b := by
  rw [derivedTensorMap_comp, Category.id_comp]

/-- A composite in the right factor of the derived tensor product. -/
lemma derivedTensorMap_split_right (a : A ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    derivedTensorMap X T a (b ≫ b') =
      derivedTensorMap X T (𝟙 A) b ≫ derivedTensorMap X T a b' := by
  rw [derivedTensorMap_comp, Category.id_comp]

/-- The derived tensor product of two isomorphisms is an isomorphism. -/
lemma isIso_derivedTensorMap (a : A ⟶ A') (b : B ⟶ B') [IsIso a] [IsIso b] :
    IsIso (derivedTensorMap X T a b) :=
  ⟨⟨derivedTensorMap X T (inv a) (inv b), by
      rw [derivedTensorMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, derivedTensorMap_id], by
      rw [derivedTensorMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, derivedTensorMap_id]⟩⟩

end Splittings

section NaiveComposition

variable {L L' M M' :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The composition `SheafHom(L, M) ⊗ SheafHom(K, L) ⟶ SheafHom(K, M)` is dinatural in `L`. -/
lemma homComplexDerivedComposition_dinatural_middle
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (l : L ⟶ L')
    (M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    derivedTensorMap X T (𝟙 (DerivedCategory.Q.obj (sheafHomComplex X L' M).obj))
          (DerivedCategory.Q.map (homMap X (𝟙 K) l)) ≫
        homComplexDerivedComposition X T K L' M =
      derivedTensorMap X T (DerivedCategory.Q.map (homMap X l (𝟙 M)))
          (𝟙 (DerivedCategory.Q.obj (sheafHomComplex X K L).obj)) ≫
        homComplexDerivedComposition X T K L M := by
  have h := homComplexDerivedComposition_natural X T (𝟙 K) l (𝟙 M)
  simp only [homMap_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- The composition `SheafHom(L, M) ⊗ SheafHom(K, L) ⟶ SheafHom(K, M)` is natural in `M`. -/
lemma homComplexDerivedComposition_natural_target
    (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (m : M ⟶ M') :
    derivedTensorMap X T (DerivedCategory.Q.map (homMap X (𝟙 L) m))
          (𝟙 (DerivedCategory.Q.obj (sheafHomComplex X K L).obj)) ≫
        homComplexDerivedComposition X T K L M' =
      homComplexDerivedComposition X T K L M ≫
        DerivedCategory.Q.map (homMap X (𝟙 K) m) := by
  have h := homComplexDerivedComposition_natural X T (𝟙 K) (𝟙 L) m
  simp only [homMap_id, CategoryTheory.Functor.map_id, derivedTensorMap_id,
    Category.id_comp] at h
  exact h

end NaiveComposition

variable (Hd : DerivedInternalHom.{u, d} X)

/-- The comparison is compatible with the compositions if `L` and `M` are K-injective. -/
theorem strictlyPerfectHomComparison_composition_of_isKInjective
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [L.IsKInjective] [M.IsKInjective] :
    derivedTensorMap X T (strictlyPerfectHomComparison X Hd L M)
          (strictlyPerfectHomComparison X Hd K L) ≫
        derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M) =
      homComplexDerivedComposition X T K L M ≫ strictlyPerfectHomComparison X Hd K M := by
  rw [derivedSheafHomComposition_eq_onKInjectiveModel]
  dsimp only [derivedCompositionOnKInjectiveModel]
  rw [strictlyPerfectHomComparison_eq_homComparison_inv,
    strictlyPerfectHomComparison_eq_homComparison_inv,
    strictlyPerfectHomComparison_eq_homComparison_inv, ← Category.assoc,
    derivedTensorMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, derivedTensorMap_id,
    Category.id_comp]

/-- The comparison is compatible with the compositions if `M` is K-injective. The case of the
K-injective resolution of `L` gives this, because `SheafHom(-, M)` preserves quasi-isomorphisms (Tag
0A95). -/
theorem strictlyPerfectHomComparison_composition_of_isKInjective_target
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [M.IsKInjective] :
    derivedTensorMap X T (strictlyPerfectHomComparison X Hd L M)
          (strictlyPerfectHomComparison X Hd K L) ≫
        derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M) =
      homComplexDerivedComposition X T K L M ≫ strictlyPerfectHomComparison X Hd K M := by
  obtain ⟨j, hqi⟩ := exists_quasiIso_to_kInjectiveResolution X L
  have : IsIso (DerivedCategory.Q.map (homMap X j (𝟙 M))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (homMap_quasiIso X (𝟙 M) j)
  have := isIso_derivedTensorMap X T (DerivedCategory.Q.map (homMap X j (𝟙 M)))
    (𝟙 (DerivedCategory.Q.obj (sheafHomComplex X K L).obj))
  rw [← cancel_epi (derivedTensorMap X T (DerivedCategory.Q.map (homMap X j (𝟙 M)))
    (𝟙 (DerivedCategory.Q.obj (sheafHomComplex X K L).obj)))]
  conv_lhs =>
    rw [← Category.assoc, ← derivedTensorMap_split_left,
      strictlyPerfectHomComparison_naturality_source, ← derivedTensorMap_comp_left,
      Category.assoc, ← derivedSheafHomMap_id_right,
      ← derivedSheafHomComposition_dinatural_middle, ← Category.assoc,
      derivedTensorMap_comp_right, derivedSheafHomMap_id_left,
      ← strictlyPerfectHomComparison_naturality_target, derivedTensorMap_split_right,
      Category.assoc,
      strictlyPerfectHomComparison_composition_of_isKInjective X T Hd K
        ((kInjectiveResolution X).obj L) M]
  conv_rhs =>
    rw [← Category.assoc, ← homComplexDerivedComposition_dinatural_middle, Category.assoc]

/-- The comparison `Q(SheafHom(K, L)) ⟶ RSheafHom(K, L)` sends the composition of internal Hom
complexes to the composition of derived internal Homs. -/
theorem strictlyPerfectHomComparison_composition
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    derivedTensorMap X T (strictlyPerfectHomComparison X Hd L M)
          (strictlyPerfectHomComparison X Hd K L) ≫
        derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M) =
      homComplexDerivedComposition X T K L M ≫ strictlyPerfectHomComparison X Hd K M := by
  obtain ⟨j, hqi⟩ := exists_quasiIso_to_kInjectiveResolution X M
  have : IsIso (DerivedCategory.Q.map j) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hqi
  rw [← cancel_mono ((Hd.hom.obj (op (DerivedCategory.Q.obj K))).map
    (DerivedCategory.Q.map j))]
  conv_lhs =>
    rw [Category.assoc, ← derivedSheafHomMap_id_left,
      derivedSheafHomComposition_natural_target, ← Category.assoc,
      derivedTensorMap_comp_left, derivedSheafHomMap_id_left,
      ← strictlyPerfectHomComparison_naturality_target, derivedTensorMap_split_left,
      Category.assoc,
      strictlyPerfectHomComparison_composition_of_isKInjective_target X T Hd K L
        ((kInjectiveResolution X).obj M)]
  conv_rhs =>
    rw [Category.assoc, ← strictlyPerfectHomComparison_naturality_target, ← Category.assoc,
      ← homComplexDerivedComposition_natural_target, Category.assoc]

end AlgebraicGeometry.RingedSite

end
