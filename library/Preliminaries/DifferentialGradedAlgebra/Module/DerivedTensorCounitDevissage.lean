/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorCounitDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Localization.Saturated.Closure
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorHom
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryProducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyPFiltrationInduction

/-!
# The modules at which the derived tensor product is the tensor product

Let `N` be a differential graded `(A, B)`-bimodule. The differential graded `A`-modules `M` for
which `M ⊗_A^𝐋 N ⟶ M ⊗_A N` is an isomorphism of `D(B, d)` are closed under direct sums, shifts and
the third term of an admissible short exact sequence.

## Main results

* `DifferentialGradedModule.isIso_of_isIso_app_regularModule`: a morphism of exact functors on
  `D(A, d)` that preserve direct sums is an isomorphism if it is an isomorphism at `A`.
* `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_iff_quasiIso`: for a resolution
  `P ⟶ M`, the morphism is an isomorphism at `M` if and only if `P ⊗_A N ⟶ M ⊗_A N` is a
  quasi-isomorphism.
* `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_directSumObj`, `…_app_shiftObj`,
  `…_app_middle_of_admissible`, `…_app_quotient_of_admissible`: the closure properties.

## References

* [Stacks Project, Tag 0BZ2](https://stacks.math.columbia.edu/tag/0BZ2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped DirectSum

universe u

namespace DCAG.NatTransDevissage

section Colimits

variable {D : Type*} [Category D] {D' : Type*} [Category D'] {F G : D ⥤ D'} (τ : F ⟶ G)

/-- Whether `τ` is invertible at `X` depends only on the isomorphism class of `X`. -/
lemma isIso_app_of_iso {X Y : D} (e : X ≅ Y) (hX : IsIso (τ.app X)) : IsIso (τ.app Y) :=
  (NatTrans.isIso_app_iff_of_iso τ e).1 hX

/-- If `F` and `G` preserve the colimit of `Z` and `τ` is invertible on `Z`, then `τ` is invertible
at the colimit. -/
lemma isIso_app_of_isColimit {J : Type*} [Category J] (Z : J ⥤ D) {c : Cocone Z}
    (hc : IsColimit c) [PreservesColimit Z F] [PreservesColimit Z G]
    (h : ∀ j, IsIso (τ.app (Z.obj j))) : IsIso (τ.app c.pt) :=
  have : IsIso (Functor.whiskerLeft Z τ) := (NatTrans.isIso_iff_isIso_app _).2 h
  isIso_app_coconePt_of_preservesColimit Z τ c hc

end Colimits

section Shift

variable {D : Type*} [Category D] [HasShift D ℤ] {D' : Type*} [Category D'] [HasShift D' ℤ]
  {F G : D ⥤ D'} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

/-- The morphism of triangles `F.mapTriangle.obj T ⟶ G.mapTriangle.obj T` with components `τ`. -/
def mapTriangleHom (T : Triangle D) : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T where
  hom₁ := τ.app _
  hom₂ := τ.app _
  hom₃ := τ.app _
  comm₁ := τ.naturality _
  comm₂ := τ.naturality _
  comm₃ :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ F.map T.mor₃ ≫ z)
          (NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁)
              (τ.naturality T.mor₃)).trans (Category.assoc _ _ _))))

/-- If `τ` is invertible at `X`, then it is invertible at the shifts of `X`. -/
lemma isIso_app_shift {X : D} (hX : IsIso (τ.app X)) (n : ℤ) : IsIso (τ.app (X⟦n⟧)) := by
  rw [NatTrans.app_shift τ n X]
  infer_instance

end Shift

section Triangulated

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {F G : D ⥤ D'} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

/-- If `τ` is invertible at the first two objects of a distinguished triangle, then it is invertible
at the third. -/
lemma isIso_app_obj₃ (T : Triangle D) (hT : T ∈ distTriang D) (h₁ : IsIso (τ.app T.obj₁))
    (h₂ : IsIso (τ.app T.obj₂)) : IsIso (τ.app T.obj₃) :=
  isIso₃_of_isIso₁₂ (mapTriangleHom τ T) (F.map_distinguished T hT)
    (G.map_distinguished T hT) h₁ h₂

/-- If `τ` is invertible at the first and the third object of a distinguished triangle, then it is
invertible at the second. -/
lemma isIso_app_obj₂ (T : Triangle D) (hT : T ∈ distTriang D) (h₁ : IsIso (τ.app T.obj₁))
    (h₃ : IsIso (τ.app T.obj₃)) : IsIso (τ.app T.obj₂) :=
  isIso₂_of_isIso₁₃ (mapTriangleHom τ T) (F.map_distinguished T hT)
    (G.map_distinguished T hT) h₁ h₃

end Triangulated

end DCAG.NatTransDevissage

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-- A morphism of `K(A, d)` is an isomorphism in `D(A, d)` if and only if it is a quasi-isomorphism.
-/
theorem isIso_q_map_iff_quasiIsomorphisms {X Y : HomotopyCategory A} (s : X ⟶ Y) :
    IsIso ((quasiIsomorphisms A).Q.map s) ↔ quasiIsomorphisms A s := by
  rw [← MorphismProperty.mem_invertedClosure_iff,
    (quasiIsomorphisms_isSaturated A).invertedClosure_eq]

/-- A homomorphism of differential graded modules is an isomorphism in `D(A, d)` if and only if it
is a quasi-isomorphism. -/
theorem isIso_q_map_toHomotopyCategory_map_iff {M N : DifferentialGradedModule A} (f : M ⟶ N) :
    IsIso ((quasiIsomorphisms A).Q.map ((toHomotopyCategory A).map f)) ↔
      QuasiIso ((forgetToCochainComplex A).map f) :=
  (isIso_q_map_iff_quasiIsomorphisms A _).trans (quasiIsomorphisms_map_iff A f)

/-- The shifts of a quasi-isomorphism are quasi-isomorphisms. -/
theorem quasiIso_shiftFunctor_map {M N : DifferentialGradedModule A} (f : M ⟶ N) (k : ℤ)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    QuasiIso ((forgetToCochainComplex A).map ((shiftFunctor A k).map f)) := by
  rw [← isIso_q_map_toHomotopyCategory_map_iff] at hf ⊢
  have : IsIso ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).map f) := hf
  exact (NatIso.isIso_map_iff ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).commShiftIso k) f).2
    (inferInstanceAs (IsIso (((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).map f)⟦k⟧')))

variable {A} in
/-- Let `τ : F ⟶ G` be a morphism of exact functors on `D(A, d)` that preserve direct sums. If `τ`
is an isomorphism at `A`, then `τ` is an isomorphism. -/
theorem isIso_of_isIso_app_regularModule {E : Type*} [Category E] [Preadditive E] [HasZeroObject E]
    [HasShift E ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor E n).Additive] [Pretriangulated E]
    {F G : derivedCategory.{u, u, u} A ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated]
      [G.IsTriangulated]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G] (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]
    (h : IsIso (τ.app ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A)))) :
      IsIso τ :=
  have := property_of_coproducts_of_two_out_of_three_of_shifts A (fun K ↦ IsIso (τ.app K))
    (fun K hK ↦ DCAG.NatTransDevissage.isIso_app_of_isColimit τ (Discrete.functor K)
      (colimit.isColimit _) fun j ↦ hK j.as)
    (fun T hT ↦ ⟨DCAG.NatTransDevissage.isIso_app_obj₃ τ T hT, DCAG.NatTransDevissage.isIso_app_obj₂
      τ T hT,
      isIso₁_of_isIso₂₃ (DCAG.NatTransDevissage.mapTriangleHom τ T) (F.map_distinguished T hT)
        (G.map_distinguished T hT)⟩)
    (DCAG.NatTransDevissage.isIso_app_shift τ h)
  NatIso.isIso_of_isIso_app τ

/-- If a functor `Φ` preserves the direct sums of `N` and `N'` and `Φ (f i)` is an isomorphism for
every `i`, then `Φ (⨁ᵢ f i)` is an isomorphism. -/
theorem isIso_map_directSumMap {ι : Type u} [DecidableEq ι]
    {N N' : ι → DifferentialGradedModule A} (f : ∀ i, N i ⟶ N' i)
    {E : Type*} [Category E] (Φ : DifferentialGradedModule A ⥤ E)
    [PreservesColimit (Discrete.functor N) Φ] [PreservesColimit (Discrete.functor N') Φ]
    (hf : ∀ i, IsIso (Φ.map (f i))) : IsIso (Φ.map (directSumMap f)) := by
  have hc := isColimitOfPreserves Φ (isColimitDirectSumObj N)
  have hc' := isColimitOfPreserves Φ (isColimitDirectSumObj N')
  let β : Discrete.functor N ⋙ Φ ≅ Discrete.functor N' ⋙ Φ :=
    Discrete.natIso (fun j ↦ asIso (Φ.map (f j.as)))
  have heq : Φ.map (directSumMap f) = (IsColimit.coconePointsIsoOfNatIso hc hc' β).hom := by
    refine hc.hom_ext fun j ↦ ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (directSumInj_comp_directSumMap f j.as)).trans (Φ.map_comp _ _))
  rw [heq]
  infer_instance

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DCAG.NatTransDevissage

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The functor `M ↦ M ⊗_A N` to `D(B, d)` preserves direct sums. -/
theorem preservesColimit_tensorFunctorToDerivedCategory (N : Bimodule A B) {ι : Type u}
    (M : ι → DifferentialGradedModule A) :
    PreservesColimit (Discrete.functor M)
      (tensorCompFunctor N ⋙ toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q) := by
  have := (tensorCompFunctorAdjunction N).leftAdjoint_preservesColimits
  have : PreservesColimit (Discrete.functor M ⋙ tensorCompFunctor N)
      (toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q) := inferInstance
  infer_instance

/-- Let `f : P ⟶ M` be a quasi-isomorphism such that `P` has no maps to acyclic modules in `K(A)`.
Then `M ⊗_A^𝐋 N ⟶ M ⊗_A N` is an isomorphism if and only if `P ⊗_A N ⟶ M ⊗_A N` is a
quasi-isomorphism. -/
theorem isIso_derivedTensorFunctorCounit_app_iff_quasiIso (N : Bimodule A B)
    {P M : DifferentialGradedModule A} (f : P ⟶ M)
    (hf : QuasiIso ((forgetToCochainComplex A).map f))
    (hP : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P)) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M)) ↔
      QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map f)) := by
  have hPiso := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ hP
  have hfiso : IsIso ((quasiIsomorphisms A).Q.map ((toHomotopyCategory A).map f)) :=
    (isIso_q_map_toHomotopyCategory_map_iff A f).2 hf
  have hTf : IsIso (((quasiIsomorphisms A).Q ⋙ derivedTensorFunctor N).map
      ((toHomotopyCategory A).map f)) := by
    change IsIso ((derivedTensorFunctor N).map
      ((quasiIsomorphisms A).Q.map ((toHomotopyCategory A).map f)))
    infer_instance
  have hplain :
      IsIso ((tensorFunctorToDerivedCategory N).map ((toHomotopyCategory A).map f)) ↔
        QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map f)) :=
    (NatIso.isIso_map_iff
      (Functor.isoWhiskerRight (tensorCompFunctorQuotientIso N) (quasiIsomorphisms B).Q)
        f).symm.trans (isIso_q_map_toHomotopyCategory_map_iff B ((tensorCompFunctor N).map f))
  rw [← hplain]
  have hnat := (derivedTensorFunctorCounit N).naturality ((toHomotopyCategory A).map f)
  refine ⟨fun hM ↦ ?_, fun hordinary ↦ ?_⟩
  · have : IsIso (((quasiIsomorphisms A).Q ⋙ derivedTensorFunctor N).map
        ((toHomotopyCategory A).map f) ≫ (derivedTensorFunctorCounit N).app _) := inferInstance
    exact IsIso.of_isIso_fac_left (f := (derivedTensorFunctorCounit N).app _) hnat.symm
  · have : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj P) ≫
        (tensorFunctorToDerivedCategory N).map ((toHomotopyCategory A).map f)) := inferInstance
    exact IsIso.of_isIso_fac_left (f := ((quasiIsomorphisms A).Q ⋙ derivedTensorFunctor N).map
      ((toHomotopyCategory A).map f)) hnat

/-- If `Mᵢ ⊗_A^𝐋 N ⟶ Mᵢ ⊗_A N` is an isomorphism for every `i`, then so is the morphism for `⨁ᵢ Mᵢ`.
-/
theorem isIso_derivedTensorFunctorCounit_app_directSumObj (N : Bimodule A B) {ι : Type u}
    (M : ι → DifferentialGradedModule A)
    (h : ∀ i, IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (M i)))) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (directSumObj M))) := by
  classical
  choose P g hg hPorth using fun i ↦ exists_isQuasiIsomorphism_leftOrthogonal.{u, u, u} (M i)
  have := preservesColimit_tensorFunctorToDerivedCategory N P
  have := preservesColimit_tensorFunctorToDerivedCategory N M
  refine (isIso_derivedTensorFunctorCounit_app_iff_quasiIso N (directSumMap g)
    (quasiIso_directSumMap g hg)
    (leftOrthogonal_acyclic_directSumObj P hPorth)).2 ?_
  rw [← isIso_q_map_toHomotopyCategory_map_iff B]
  exact isIso_map_directSumMap A g
    (tensorCompFunctor N ⋙ toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q)
    (fun i ↦ (isIso_q_map_toHomotopyCategory_map_iff B _).2
      ((isIso_derivedTensorFunctorCounit_app_iff_quasiIso N (g i)
        (quasiIso_of_isQuasiIsomorphism _ (hg i)) (hPorth i)).1 (h i)))

/-- If `M ⊗_A^𝐋 N ⟶ M ⊗_A N` is an isomorphism, then so is the morphism for `M[k]`. -/
theorem isIso_derivedTensorFunctorCounit_app_shiftObj (N : Bimodule A B)
    (M : DifferentialGradedModule A) (k : ℤ)
    (h : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M))) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (shift M k))) :=
  isIso_app_of_iso (derivedTensorFunctorCounit N)
    (quotientShiftIso M k).symm
    (isIso_app_shift (derivedTensorFunctorCounit N) h k)

/-- Let `K ⟶ L ⟶ M` be an admissible short exact sequence. If `- ⊗_A^𝐋 N ⟶ - ⊗_A N` is an
isomorphism at `K` and `M`, then also at `L`. -/
theorem isIso_derivedTensorFunctorCounit_app_middle_of_admissible (N : Bimodule A B)
    {K L M : DifferentialGradedModule A} (i : K ⟶ L) (p : L ⟶ M)
    (hip : IsAdmissibleShortExact i p)
    (hK : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj K)))
    (hM : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M))) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj L)) :=
  isIso_app_obj₂ (derivedTensorFunctorCounit N) (associatedTriangle i p hip)
    (isDistinguishedTriangle_associatedTriangle i p hip) hK hM

/-- Let `K ⟶ L ⟶ M` be an admissible short exact sequence. If `- ⊗_A^𝐋 N ⟶ - ⊗_A N` is an
isomorphism at `K` and `L`, then also at `M`. -/
theorem isIso_derivedTensorFunctorCounit_app_quotient_of_admissible (N : Bimodule A B)
    {K L M : DifferentialGradedModule A} (i : K ⟶ L) (p : L ⟶ M)
    (hip : IsAdmissibleShortExact i p)
    (hK : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj K)))
    (hL : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj L))) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M)) :=
  isIso_app_obj₃ (derivedTensorFunctorCounit N) (associatedTriangle i p hip)
    (isDistinguishedTriangle_associatedTriangle i p hip) hK hL

/-- Whether `M ⊗_A^𝐋 N ⟶ M ⊗_A N` is an isomorphism depends only on the isomorphism class of `M`. -/
theorem isIso_derivedTensorFunctorCounit_app_of_iso (N : Bimodule A B)
    {M M' : DifferentialGradedModule A} (e : M ≅ M')
    (h : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M))) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M')) :=
  isIso_app_of_iso (Functor.whiskerLeft (toHomotopyCategory A) (derivedTensorFunctorCounit N))
    e h

end DifferentialGraded.Bimodule
