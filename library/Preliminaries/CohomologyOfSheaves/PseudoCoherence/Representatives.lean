/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Iso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModulesOfLE
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence and representatives in the derived category

Let `X` be a ringed space. An object of the derived category of `O_X`-modules is
`m`-pseudo-coherent as soon as it is approximated locally by strictly perfect complexes in the
derived category, and then every complex which represents it is `m`-pseudo-coherent.

## Main results

* `AlgebraicGeometry.RingedSpace.exists_local_lift_homotopy_of_le`: local lifts up to homotopy of
  morphisms from a strictly perfect complex on an open subspace, on a smaller open of `X`.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_iso`: every representative of an
  `m`-pseudo-coherent object is `m`-pseudo-coherent.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_derived_approximation`: the local
  criterion in the derived category.

## References

* [Stacks Project, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}}

/-- Restriction to an open subspace of a morphism of complexes of `O_X`-modules. -/
def restrictComplexMap {A B : CochainComplex (OXMod.{u, u} X) ℤ} (φ : A ⟶ B)
    (U : Opens X.carrier) : restrictComplex A U ⟶ restrictComplex B U :=
  ((restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ)).map φ

/-- The restriction of a morphism of complexes which is an isomorphism on cohomology in degree `j`
is one. -/
theorem isIso_homologyMap_restrictComplexMap {A B : CochainComplex (OXMod.{u, u} X) ℤ} (φ : A ⟶ B)
    (U : Opens X.carrier) (j : ℤ) (h : IsIso (HomologicalComplex.homologyMap φ j)) :
    IsIso (HomologicalComplex.homologyMap (restrictComplexMap φ U) j) :=
  isIso_homologyMap_mapHomologicalComplex (restrictModules X U) φ j h

/-- The restriction of a morphism of complexes which is an epimorphism on cohomology in degree `j`
is one. -/
theorem epi_homologyMap_restrictComplexMap {A B : CochainComplex (OXMod.{u, u} X) ℤ} (φ : A ⟶ B)
    (U : Opens X.carrier) (j : ℤ) (h : Epi (HomologicalComplex.homologyMap φ j)) :
    Epi (HomologicalComplex.homologyMap (restrictComplexMap φ U) j) :=
  epi_homologyMap_mapHomologicalComplex (restrictModules X U) φ j h

/-- The homology of the restriction of a complex is the restriction of its homology. -/
def restrictComplexHomologyIso (E : CochainComplex (OXMod.{u, u} X) ℤ) (U : Opens X.carrier)
    (i : ℤ) : (restrictComplex E U).homology i ≅ (restrictModules X U).obj (E.homology i) :=
  ((restrictModules X U).mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) i).app E

/-- The restriction of a complex has no cohomology in the degrees in which the complex has none. -/
theorem isZero_homology_restrictComplex (E : CochainComplex (OXMod.{u, u} X) ℤ)
    (U : Opens X.carrier) (i : ℤ) (h : IsZero (E.homology i)) :
    IsZero ((restrictComplex E U).homology i) :=
  ((restrictModules X U).map_isZero h).of_iso (restrictComplexHomologyIso E U i)

variable {U : Opens X.carrier} {P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}

/-- Let `α : P ⟶ A` be a morphism of complexes of `O_U`-modules with `P` strictly perfect and
`Pʲ = 0` for `j < a`, and let `f : B ⟶ A` be a morphism which is an isomorphism on cohomology in
degrees above `a` and an epimorphism in degree `a`. Then every point of `U` has an open
neighbourhood `W ≤ U` in `X` on which `α` lifts through `f` up to homotopy. -/
theorem exists_local_lift_homotopy_of_le
    {A B : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (α : P ⟶ A) (f : B ⟶ A) (a : ℤ) (hP : IsStrictlyPerfect P)
    (hPa : ∀ j : ℤ, j < a → IsZero (P.X j))
    (hf_gt : ∀ j : ℤ, a < j → IsIso (HomologicalComplex.homologyMap f j))
    (hf_a : Epi (HomologicalComplex.homologyMap f a)) (x : X.carrier) (hxU : x ∈ U) :
    ∃ (W : Opens X.carrier) (hWU : W ≤ U), x ∈ W ∧
      ∃ β : ((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
          ((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).obj B,
        Nonempty (Homotopy
          (β ≫ ((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          (((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).map α)) := by
  obtain ⟨V, hxV, β, ⟨H⟩⟩ := exists_local_lift_homotopy α f a hP hPa hf_gt hf_a ⟨x, hxU⟩
  have hWU : (U.overEquivalence.inverse.obj V).left ≤ U :=
    leOfHom (U.overEquivalence.inverse.obj V).hom
  have hWV (p : U) (hp : p.1 ∈ (U.overEquivalence.inverse.obj V).left) : p ∈ V :=
    Subtype.val_injective.mem_set_image.1 hp
  exact ⟨_, hWU, ⟨⟨x, hxU⟩, hxV, rfl⟩, restrictOverComplexHom hWU V hWV β,
    ⟨(Homotopy.ofEq (by rw [restrictOverComplexHom_comp, restrictOverComplexHom_map])).trans
      ((restrictOverHomotopy hWU V hWV H).trans
        (Homotopy.ofEq (restrictOverComplexHom_map hWU V hWV α)))⟩⟩

/-- Let `K` be a complex of `O_X`-modules, let `f : K|_U ⟶ A` be a quasi-isomorphism of complexes of
`O_U`-modules and let `α : P ⟶ A` be a morphism from a strictly perfect complex which is an
isomorphism on cohomology in degrees above `m` and an epimorphism in degree `m`. Then every point of
`U` has an open neighbourhood `W` in `X` on which `K|_W` receives such a morphism. -/
theorem exists_local_strictlyPerfect_approximation {K : CochainComplex (OXMod.{u, u} X) ℤ}
    {A : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (hP : IsStrictlyPerfect P) (m : ℤ) (α : P ⟶ A)
    (hα : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hα₀ : Epi (HomologicalComplex.homologyMap α m))
    (f : restrictComplex K U ⟶ A)
    (hf : ∀ j : ℤ, IsIso (HomologicalComplex.homologyMap f j))
    (x : X.carrier) (hxU : x ∈ U) :
    ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ P' : CochainComplex (OXMod.{u, u} (X.restrict W.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P' ∧
        ∃ β : P' ⟶ restrictComplex K W,
          (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j)) ∧
          Epi (HomologicalComplex.homologyMap β m) := by
  obtain ⟨a, ha⟩ := hP.exists_forall_lt_isZero
  obtain ⟨W, hWU, hxW, β, ⟨H⟩⟩ := exists_local_lift_homotopy_of_le α f a hP ha
    (fun j _ ↦ hf j) (have := hf a; IsIso.epi_of_iso _) x hxU
  have hfW (j : ℤ) := isIso_homologyMap_mapHomologicalComplex (restrictModulesOfLE X hWU) f j (hf j)
  refine ⟨W, hxW, _, isStrictlyPerfect_restrictModulesOfLE hWU hP,
    β ≫ (restrictComplexOfLEIso X hWU K).hom, fun j hj ↦ ?_, ?_⟩
  · exact isIso_homologyMap_comp _ _ j (isIso_homologyMap_of_homotopy H j (hfW j)
      (isIso_homologyMap_mapHomologicalComplex _ α j (hα j hj))) (isIso_homologyMap_of_iso _ j)
  · exact epi_homologyMap_comp _ _ m (epi_homologyMap_of_homotopy H m (hfW m)
      (epi_homologyMap_mapHomologicalComplex _ α m hα₀)) (epi_homologyMap_of_iso _ m)

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- Every complex which represents an `m`-pseudo-coherent object of the derived category is
`m`-pseudo-coherent. -/
@[stacks 08CC "part (2)", sga "6 I 2.2" "a)"]
theorem isPseudoCoherentComplexFrom_of_iso (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ)
    (hE : IsPseudoCoherentFrom E m) (K : CochainComplex (OXMod.{u, u} X) ℤ)
    (e : DerivedCategory.Q.obj K ≅ E) : IsPseudoCoherentComplexFrom K m := by
  obtain ⟨K', hK', ⟨e'⟩⟩ := hE
  obtain ⟨G, γ, f, hf, hfac⟩ := DerivedCategory.left_fac (e' ≪≫ e.symm).hom
  have hγiso : IsIso (DerivedCategory.Q.map γ) := by
    rw [← (IsIso.eq_comp_inv _).1 hfac]
    infer_instance
  intro x
  obtain ⟨U, hxU, P, hP, α, hα, hα₀⟩ := hK' x
  have hγ (j : ℤ) := isIso_homologyMap_restrictComplexMap γ U j
    (isIso_homologyMap_of_isIso_Q_map γ hγiso j)
  exact exists_local_strictlyPerfect_approximation hP m (α ≫ restrictComplexMap γ U)
    (fun j hj ↦ isIso_homologyMap_comp _ _ j (hα j hj) (hγ j))
    (epi_homologyMap_comp _ _ m hα₀ (have := hγ m; IsIso.epi_of_iso _)) (restrictComplexMap f U)
    (fun j ↦ isIso_homologyMap_restrictComplexMap f U j
      (isIso_homologyMap_of_isIso_Q_map f hf j)) x hxU

/-- An object is pseudo-coherent exactly when it is `m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherent_iff_forall (E : DerivedCategory (OXMod.{u, u} X)) :
    IsPseudoCoherent E ↔ ∀ m : ℤ, IsPseudoCoherentFrom E m :=
  ⟨fun h m ↦ IsPseudoCoherent.isPseudoCoherentFrom h m, fun h ↦ ⟨DerivedCategory.Q.objPreimage E,
    fun m ↦ isPseudoCoherentComplexFrom_of_iso E m (h m) _ (DerivedCategory.Q.objObjPreimageIso E),
    ⟨DerivedCategory.Q.objObjPreimageIso E⟩⟩⟩

/-- Let `E` be an object of the derived category of `O_X`-modules, represented by a complex `K`.
Suppose that every point of `X` has an open neighbourhood `U` on which some strictly perfect complex
maps to `K|_U` in the derived category by a morphism which is an isomorphism on cohomology in
degrees above `m` and an epimorphism in degree `m`. Then `E` is `m`-pseudo-coherent. -/
@[stacks 08CC "part (1)", sga "6 I 2.2" "b) (ii')=>(ii)"]
theorem isPseudoCoherentFrom_of_local_derived_approximation
    [∀ U : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ) (K : CochainComplex (OXMod.{u, u} X) ℤ)
    (e : DerivedCategory.Q.obj K ≅ E)
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧
        ∃ α : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (restrictComplex K U),
          (∀ j : ℤ, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map α)) ∧
          Epi ((DerivedCategory.homologyFunctor _ m).map α)) :
    IsPseudoCoherentFrom E m := by
  refine ⟨K, fun x ↦ ?_, ⟨e⟩⟩
  obtain ⟨U, hxU, P, hP, α, hα, hα₀⟩ := h x
  obtain ⟨G, γ, f, hf, hfac⟩ := DerivedCategory.left_fac α
  exact exists_local_strictlyPerfect_approximation hP m γ
    (fun j hj ↦ isIso_homologyMap_of_left_fac α γ f hf hfac j (hα j hj))
    (epi_homologyMap_of_left_fac α γ f hf hfac m hα₀) f
    (fun j ↦ isIso_homologyMap_of_isIso_Q_map f hf j) x hxU

end AlgebraicGeometry.RingedSpace

end
