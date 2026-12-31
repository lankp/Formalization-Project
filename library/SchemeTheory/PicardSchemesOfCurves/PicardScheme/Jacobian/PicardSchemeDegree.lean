/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardSchemeDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChart
import SchemeTheory.PicardSchemesOfCurves.Degree.LocallyConstant

/-!
# The degree components of a Picard scheme

Let $P$ be a group scheme over $S$ that represents the rigidified Picard functor
$\operatorname{Pic}_{X/S,\sigma}$ of a flat proper relative curve $X \to S$ with a section. The
degree of the universal class of $X_P$ on the fibres of $X_P \to P$ is locally constant, so $P$ is
the disjoint union of the open and closed subschemes $P^d$ where it is $d$. A morphism $T \to P$
factors through $P^d$ if and only if its class has degree $d$ on every fibre. The component $P^0$ is
a subgroup scheme and represents the functor $\operatorname{Pic}^0_{X/S,\sigma}$.

## Main definitions

* `DCAG.RigidifiedPicard.homElt`, `DCAG.RigidifiedPicard.eltHom`: the bijection between the
  morphisms $T \to P$ and the elements of $\operatorname{Pic}_{X/S,\sigma}(T)$.
* `DCAG.RigidifiedPicard.universalClass`: the universal class.
* `DCAG.RigidifiedPicard.degreeLocus`: the open and closed subscheme $P^d$.
* `DCAG.RigidifiedPicard.degreeLocusZeroRepresentableBy`: $P^0$ represents
  $\operatorname{Pic}^0_{X/S,\sigma}$.

## Main results

* `DCAG.RigidifiedPicard.exists_comp_degreeLocusι_eq_iff`: the morphisms to $P^d$.
* `DCAG.RigidifiedPicard.isClopen_degreeLocus`, `DCAG.RigidifiedPicard.degreeLocus_disjoint`,
  `DCAG.RigidifiedPicard.iSup_degreeLocus`: the decomposition of $P$.
* `DCAG.RigidifiedPicard.exists_openSubgroupScheme_degreeLocus_zero`: $P^0$ is an open subgroup
  scheme.

## References

* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Morphisms to a group scheme that represents the rigidified Picard functor -/

section Represented

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) (P : Grp (Over S)) (e : yonedaGrp.obj P ≅ functor f σ hσ)

/-- The element of $\operatorname{Pic}_{X/S,\sigma}(T)$ of a morphism $T \to P$. -/
def homElt {T : Over S} (a : T ⟶ P.X) : (functor f σ hσ ⋙ forget GrpCat).obj (op T) :=
  (e.hom.app (op T)).hom a

/-- The morphism $T \to P$ of an element of $\operatorname{Pic}_{X/S,\sigma}(T)$. -/
def eltHom {T : Over S} (y : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) : T ⟶ P.X :=
  (e.inv.app (op T)).hom y

/-- The element of the morphism of `y` is `y`. -/
@[simp]
theorem homElt_eltHom {T : Over S} (y : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) :
    homElt f σ hσ P e (eltHom f σ hσ P e y) = y :=
  congrArg (fun φ ↦ GrpCat.Hom.hom φ y) (e.inv_hom_id_app (op T))

/-- The morphism of the element of `a` is `a`. -/
@[simp]
theorem eltHom_homElt {T : Over S} (a : T ⟶ P.X) :
    eltHom f σ hσ P e (homElt f σ hσ P e a) = a :=
  congrArg (fun φ ↦ GrpCat.Hom.hom φ a) (e.hom_inv_id_app (op T))

/-- A morphism to $P$ is determined by its element. -/
theorem homElt_injective {T : Over S} : Function.Injective (homElt f σ hσ P e (T := T)) :=
  Function.LeftInverse.injective (eltHom_homElt f σ hσ P e)

/-- The element of `b ≫ a` is the image of the element of `a` under the map along `b`. -/
theorem homElt_comp {T T' : Over S} (b : T' ⟶ T) (a : T ⟶ P.X) :
    homElt f σ hσ P e (b ≫ a) = (functor f σ hσ ⋙ forget GrpCat).map b.op (homElt f σ hσ P e a) :=
  congrArg (fun φ ↦ GrpCat.Hom.hom φ a) (e.hom.naturality b.op)

/-- The element of a product of morphisms is the product of the elements. -/
theorem homElt_mul {T : Over S} (a b : T ⟶ P.X) :
    homElt f σ hσ P e (a * b) = homElt f σ hσ P e a * homElt f σ hσ P e b :=
  (e.hom.app (op T)).hom.map_mul a b

/-- The element of the unit morphism is the unit. -/
theorem homElt_one {T : Over S} : homElt f σ hσ P e (1 : T ⟶ P.X) = 1 :=
  (e.hom.app (op T)).hom.map_one

/-- The element of the inverse of a morphism is the inverse of the element. -/
theorem homElt_inv {T : Over S} (a : T ⟶ P.X) :
    homElt f σ hσ P e a⁻¹ = (homElt f σ hσ P e a)⁻¹ :=
  (e.hom.app (op T)).hom.map_inv a

/-- The universal class of $X_P$: the class of the identity of $P$. -/
def universalClass : DCAG.Picard.ofScheme (bc f P.X) :=
  classOfElt f σ hσ (homElt f σ hσ P e (𝟙 P.X))

/-- The class of a morphism $a : T \to P$ is the pullback of the universal class. -/
theorem classOfElt_homElt {T : Over S} (a : T ⟶ P.X) :
    classOfElt f σ hσ (homElt f σ hσ P e a) =
      DCAG.Picard.schemePullbackClass (bcMap f a) (universalClass f σ hσ P e) := by
  rw [universalClass, ← functor_map_val, ← homElt_comp, Category.comp_id]

end Represented

/-! ### The degree components -/

variable [Flat f] [LocallyOfFinitePresentation f] [IsProper f]
  (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) (P : Grp (Over S)) (e : yonedaGrp.obj P ≅ functor f σ hσ)

/-- The degree of the universal class on the fibre of $X_P \to P$ over a point of $P$. -/
def degreeFunction : P.X.left → ℤ :=
  relativeInvertibleDegreeHom (bcProj f P.X) (topologicalKrullDim_fiber_bcProj_le f hdim P.X)
    (universalClass f σ hσ P e)

/-- The degree of the universal class is locally constant. -/
theorem isLocallyConstant_degreeFunction : IsLocallyConstant (degreeFunction f hdim σ hσ P e) :=
  isLocallyConstant_relativeInvertibleDegreeHom (bcProj f P.X) _ (finitePresentation_bcProj f P.X) _

/-- The open subscheme $P^d$ of $P$ where the universal class has degree $d$. -/
def degreeLocus (d : ℤ) : P.X.left.Opens :=
  ⟨degreeFunction f hdim σ hσ P e ⁻¹' {d},
    (isLocallyConstant_degreeFunction f hdim σ hσ P e).isOpen_fiber d⟩

/-- The subscheme $P^d$ is open and closed in $P$. -/
theorem isClopen_degreeLocus (d : ℤ) : IsClopen (degreeLocus f hdim σ hσ P e d : Set P.X.left) :=
  ⟨(isLocallyConstant_degreeFunction f hdim σ hσ P e).isClosed_fiber d,
    (isLocallyConstant_degreeFunction f hdim σ hσ P e).isOpen_fiber d⟩

/-- For $d \ne d'$ the subschemes $P^d$ and $P^{d'}$ are disjoint. -/
theorem degreeLocus_disjoint {d d' : ℤ} (h : d ≠ d') :
    Disjoint (degreeLocus f hdim σ hσ P e d : Set P.X.left) (degreeLocus f hdim σ hσ P e d') :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ h (h₁.symm.trans h₂)

/-- The subschemes $P^d$ cover $P$. -/
theorem iSup_degreeLocus : ⨆ d, degreeLocus f hdim σ hσ P e d = ⊤ :=
  top_unique fun _ _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨_, rfl⟩

/-- A morphism $a : T \to P$ maps into $P^d$ if and only if its class has degree $d$ on every fibre
of $X_T \to T$. -/
theorem range_subset_degreeLocus_iff {T : Over S} (a : T ⟶ P.X) (d : ℤ) :
    Set.range a.left ⊆ (degreeLocus f hdim σ hσ P e d : Set P.X.left) ↔
      ∀ t : T.left, relativeInvertibleDegreeHomAt (bcProj f T)
        (topologicalKrullDim_fiber_bcProj_le f hdim T) t
          (classOfElt f σ hσ (homElt f σ hσ P e a)) = d := by
  rw [classOfElt_homElt, Set.range_subset_iff]
  exact forall_congr' fun t ↦ (Eq.congr_left
    (relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback (bcMap_isPullback_proj f a)
      (topologicalKrullDim_fiber_bcProj_le f hdim P.X) _ t _)).symm

/-- The scheme $P^d$ over $S$. It is an abbreviation, so that the results on `Over.restrict`
apply. -/
abbrev degreeLocusOver (d : ℤ) : Over S :=
  DCAG.Hilbert.Over.restrict P.X (degreeLocus f hdim σ hσ P e d)

/-- The inclusion of $P^d$ into $P$ over $S$. It is an abbreviation, so that the results on
`Over.restrictι` apply. -/
abbrev degreeLocusι (d : ℤ) : degreeLocusOver f hdim σ hσ P e d ⟶ P.X :=
  DCAG.Hilbert.Over.restrictι P.X (degreeLocus f hdim σ hσ P e d)

/-- A morphism $T \to P$ factors through $P^d$ if and only if its class has degree $d$ on every
fibre of $X_T \to T$. -/
theorem exists_comp_degreeLocusι_eq_iff {T : Over S} (a : T ⟶ P.X) (d : ℤ) :
    (∃ a' : T ⟶ degreeLocusOver f hdim σ hσ P e d, a' ≫ degreeLocusι f hdim σ hσ P e d = a) ↔
      ∀ t : T.left, relativeInvertibleDegreeHomAt (bcProj f T)
        (topologicalKrullDim_fiber_bcProj_le f hdim T) t
          (classOfElt f σ hσ (homElt f σ hσ P e a)) = d := by
  rw [DCAG.Hilbert.Over.exists_comp_restrictι_eq_iff, range_subset_degreeLocus_iff]

/-- The class of a morphism to $P^d$ has degree $d$ on every fibre. -/
theorem degree_of_degreeLocus {T : Over S} (d : ℤ)
    (a : T ⟶ degreeLocusOver f hdim σ hσ P e d) (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
      (classOfElt f σ hσ (homElt f σ hσ P e (a ≫ degreeLocusι f hdim σ hσ P e d))) = d :=
  (exists_comp_degreeLocusι_eq_iff f hdim σ hσ P e _ d).1 ⟨a, rfl⟩ t

/-! ### The component of degree zero -/

/-- The element of $\operatorname{Pic}^0_{X/S,\sigma}(T)$ of a morphism $T \to P^0$. -/
def toZero {T : Over S} (a : T ⟶ degreeLocusOver f hdim σ hσ P e 0) :
    (functorZero f hdim σ hσ ⋙ forget GrpCat).obj (op T) :=
  Multiplicative.ofAdd
    ⟨Multiplicative.toAdd (homElt f σ hσ P e (a ≫ degreeLocusι f hdim σ hσ P e 0)),
      (mem_groupZero_iff f hdim σ hσ T _).2 (degree_of_degreeLocus f hdim σ hσ P e 0 a)⟩

/-- The morphisms $T \to P^0$ correspond to the elements of
$\operatorname{Pic}^0_{X/S,\sigma}(T)$. -/
theorem toZero_bijective {T : Over S} : Function.Bijective (toZero f hdim σ hσ P e (T := T)) := by
  refine ⟨fun a a' h ↦ ?_, fun x ↦ ?_⟩
  · refine (cancel_mono (degreeLocusι f hdim σ hσ P e 0)).1 (homElt_injective f σ hσ P e ?_)
    exact congrArg (fun z : Multiplicative (groupZero f hdim σ hσ T) ↦
      Multiplicative.ofAdd (Multiplicative.toAdd z).1) h
  · let y : (functor f σ hσ ⋙ forget GrpCat).obj (op T) :=
      Multiplicative.ofAdd (Multiplicative.toAdd x : groupZero f hdim σ hσ T).1
    obtain ⟨a, ha⟩ := (exists_comp_degreeLocusι_eq_iff f hdim σ hσ P e (eltHom f σ hσ P e y) 0).2
      ((homElt_eltHom f σ hσ P e y).symm ▸
        (mem_groupZero_iff f hdim σ hσ T _).1 (Multiplicative.toAdd x).2)
    exact ⟨a, congrArg Multiplicative.ofAdd (Subtype.ext
      ((congrArg (homElt f σ hσ P e) ha).trans (homElt_eltHom f σ hσ P e y)))⟩

/-- The scheme $P^0$ represents the functor $\operatorname{Pic}^0_{X/S,\sigma}$. -/
def degreeLocusZeroRepresentableBy :
    (functorZero f hdim σ hσ ⋙ forget GrpCat).RepresentableBy
      (degreeLocusOver f hdim σ hσ P e 0) where
  homEquiv := Equiv.ofBijective _ (toZero_bijective f hdim σ hσ P e)
  homEquiv_comp b a := congrArg Multiplicative.ofAdd (Subtype.ext
    ((congrArg (homElt f σ hσ P e) (Category.assoc b a _)).trans (homElt_comp f σ hσ P e b _)))

/-- The scheme $P^0$ is an open subgroup scheme of $P$. This is [Stacks, Tag 0BA0] (3). -/
theorem exists_openSubgroupScheme_degreeLocus_zero :
    ∃ K : OpenSubgroupScheme P, ∃ i : degreeLocusOver f hdim σ hσ P e 0 ≅ K.carrier.X,
      degreeLocusι f hdim σ hσ P e 0 = i.hom ≫ K.ι.hom.hom := by
  have : IsOpenImmersion (degreeLocusι f hdim σ hσ P e 0).left :=
    inferInstanceAs (IsOpenImmersion (degreeLocus f hdim σ hσ P e 0).ι)
  rw [isOpenSubgroupScheme_iff_factor]
  refine ⟨?_, ?_, ?_⟩
  · refine (exists_comp_degreeLocusι_eq_iff f hdim σ hσ P e _ 0).2 fun t ↦ ?_
    rw [MonObj.one_eq_one, homElt_one, classOfElt_one, map_zero]
  · have hmul : (degreeLocusι f hdim σ hσ P e 0 ⊗ₘ degreeLocusι f hdim σ hσ P e 0) ≫ μ[P.X] =
        (fst _ _ ≫ degreeLocusι f hdim σ hσ P e 0) *
          (snd _ _ ≫ degreeLocusι f hdim σ hσ P e 0) := by
      simp [Hom.mul_def]
    refine (exists_comp_degreeLocusι_eq_iff f hdim σ hσ P e _ 0).2 fun t ↦ ?_
    rw [hmul, homElt_mul, classOfElt_mul, map_add, degree_of_degreeLocus f hdim σ hσ P e,
      degree_of_degreeLocus f hdim σ hσ P e, add_zero]
  · refine (exists_comp_degreeLocusι_eq_iff f hdim σ hσ P e _ 0).2 fun t ↦ ?_
    have h := degree_of_degreeLocus f hdim σ hσ P e 0 (𝟙 _) t
    rw [Category.id_comp] at h
    rw [← Hom.inv_def, homElt_inv, classOfElt_inv, map_neg, h, neg_zero]

end DCAG.RigidifiedPicard

end
