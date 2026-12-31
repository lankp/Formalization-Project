/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/CohomologyOpenSubfunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatRankOpenUniversal
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.RigidifiedPicardDegree
public import SchemeTheory.Schemes.PicardScheme.Jacobian.OpenSubfunctor
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDerivedPushforward
import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreRank

/-!
# The open subfunctor of the rigidified Picard functor with invertible direct image

Let $f : X \to S$ be flat, proper and locally of finite presentation with a section $\sigma$, and
let $\theta$ be a Picard class of $X$. The rigidified classes $x$ of $X_T$ for which $Rf_{T,*}$ of
$x + \operatorname{pr}_X^*\theta$ is an invertible module placed in degree zero form an open
subfunctor of the rigidified Picard functor.

## Main definitions

* `DCAG.RigidifiedPicard.classOfElt`: the Picard class of an element of the rigidified functor.
* `DCAG.RigidifiedPicard.IsCohomologyClass`: the condition on a class.
* `DCAG.RigidifiedPicard.cohomologySubfunctor`: the subfunctor.

## Main results

* `DCAG.RigidifiedPicard.exists_opens_isCohomologyClass_iff`: the condition is open on the base.
* `DCAG.RigidifiedPicard.isOpenSubfunctor_cohomologySubfunctor`: the subfunctor is open.

## References

* [Stacks Project, Tag 0B9V](https://stacks.math.columbia.edu/tag/0B9V)
* [Stacks Project, Tag 0B9S](https://stacks.math.columbia.edu/tag/0B9S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The pullback of the module chosen in a Picard class is isomorphic to the module chosen in the
pullback of the class. -/
theorem nonempty_iso_pullback_picardRepresentative {Y Z : Scheme.{u}} (h : Y ⟶ Z)
    (c : DCAG.Picard.ofScheme Z) :
    Nonempty ((Scheme.Modules.pullback h).obj (DCAG.Picard.picardRepresentative _ c).obj ≅
      (DCAG.Picard.picardRepresentative _ (DCAG.Picard.schemePullbackClass h c)).obj) :=
  (DCAG.PicardCurve.nonempty_rep_schemePullbackClass_iso h c).map Iso.symm

/-! ### The Picard class of an element of the rigidified functor -/

section Class

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The Picard class of $X_T$ of an element of $\operatorname{Pic}_{X/S,\sigma}(T)$. It is an
abbreviation, so that the results on `smallEquiv` apply. -/
abbrev classOfElt {T : Over S} (x : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) :
    DCAG.Picard.ofScheme (bc f T) :=
  smallEquiv _ ((Multiplicative.toAdd x : group f σ hσ T) : DCAG.Picard.smallOfScheme (bc f T))

/-- The class of the image of an element under the map of $\operatorname{Pic}_{X/S,\sigma}$ along
$g : T' \to T$ is the pullback of its class. -/
theorem functor_map_val {T T' : Over S} (g : T' ⟶ T)
    (x : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) :
    classOfElt f σ hσ ((functor f σ hσ ⋙ forget GrpCat).map g.op x) =
      DCAG.Picard.schemePullbackClass (bcMap f g) (classOfElt f σ hσ x) :=
  smallEquiv_smallSchemePullbackClassHom _ _

/-- Two elements of $\operatorname{Pic}_{X/S,\sigma}(T)$ with the same class are equal. -/
theorem ext_functor {T : Over S} {z z' : (functor f σ hσ ⋙ forget GrpCat).obj (op T)}
    (h : classOfElt f σ hσ z = classOfElt f σ hσ z') : z = z' :=
  congrArg Multiplicative.ofAdd (Subtype.ext ((smallEquiv (bc f T)).injective h) :
    (Multiplicative.toAdd z : group f σ hσ T) = Multiplicative.toAdd z')

/-- The class of an element of $\operatorname{Pic}_{X/S,\sigma}(T)$ is killed by the pullback along
the section. -/
theorem schemePullbackClass_bcSection_classOfElt {T : Over S}
    (x : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) :
    DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) (classOfElt f σ hσ x) = 0 :=
  (mem_group_iff f σ hσ T _).1 (Multiplicative.toAdd x : group f σ hσ T).2

/-- The class of a product is the sum of the classes. -/
theorem classOfElt_mul {T : Over S} (x y : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) :
    classOfElt f σ hσ (x * y) = classOfElt f σ hσ x + classOfElt f σ hσ y :=
  map_add (smallEquiv (bc f T)) _ _

/-- The class of an inverse is the negative of the class. -/
theorem classOfElt_inv {T : Over S} (x : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) :
    classOfElt f σ hσ x⁻¹ = -classOfElt f σ hσ x :=
  map_neg (smallEquiv (bc f T)) _

/-- The class of the identity element is zero. -/
theorem classOfElt_one {T : Over S} :
    classOfElt f σ hσ (1 : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) = 0 :=
  map_zero (smallEquiv (bc f T))

/-- The element of $\operatorname{Pic}_{X/S,\sigma}(T)$ with a given rigidified class. -/
def mkElt {T : Over S} (c : DCAG.Picard.ofScheme (bc f T))
    (hc : DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) c = 0) :
    (functor f σ hσ ⋙ forget GrpCat).obj (op T) :=
  Multiplicative.ofAdd (⟨(smallEquiv (bc f T)).symm c, (mem_group_iff f σ hσ T _).2 (by
    rwa [AddEquiv.apply_symm_apply])⟩ : group f σ hσ T)

/-- The class of `mkElt f σ hσ c hc` is `c`. -/
theorem classOfElt_mkElt {T : Over S} (c : DCAG.Picard.ofScheme (bc f T))
    (hc : DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) c = 0) :
    classOfElt f σ hσ (mkElt f σ hσ c hc) = c :=
  AddEquiv.apply_symm_apply _ _

end Class

/-! ### The condition on a class -/

/-- The condition that $Rf_{T,*}$ of $c + \operatorname{pr}_X^*\theta$ is an invertible module
placed in degree zero. -/
def IsCohomologyClass (θ : DCAG.Picard.ofScheme X) (T : Over S)
    (c : DCAG.Picard.ofScheme (bc f T)) : Prop :=
  HasDerivedPushforwardRank (bcProj f T) (DCAG.Picard.picardRepresentative _
    (c + DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ)).obj 0 1

/-- The pullback of a class $c$ of $X_T$ along $g : T' \to T$ satisfies the condition if and only
if $Rf_{T',*}$ of the pullback of the module chosen in $c + \operatorname{pr}_X^*\theta$ is an
invertible module placed in degree zero. -/
theorem isCohomologyClass_bcMap_iff (θ : DCAG.Picard.ofScheme X) {T T' : Over S}
    (g : T' ⟶ T) (c : DCAG.Picard.ofScheme (bc f T)) :
    IsCohomologyClass f θ T' (DCAG.Picard.schemePullbackClass (bcMap f g) c) ↔
      HasDerivedPushforwardRank (bcProj f T') ((Scheme.Modules.pullback (bcMap f g)).obj
        (DCAG.Picard.picardRepresentative _
          (c + DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ)).obj) 0 1 := by
  obtain ⟨e⟩ := nonempty_iso_pullback_picardRepresentative (bcMap f g)
    (c + DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ)
  rw [hasDerivedPushforwardRank_congr e, IsCohomologyClass, DCAG.Picard.schemePullbackClass_add,
    DCAG.Picard.schemePullbackClass_comp, bcMap_fst]

section Open

variable [LocallyOfFinitePresentation f] [IsProper f]

/-- The base change $X_T \to T$ of $f$ is of finite presentation. -/
theorem finitePresentation_bcProj (T : Over S) : FinitePresentation (bcProj f T) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable [Flat f]

omit [LocallyOfFinitePresentation f] [IsProper f] in
/-- The base change $X_T \to T$ of a flat morphism is flat. -/
instance flat_bcProj (T : Over S) : Flat (bcProj f T) :=
  inferInstanceAs (Flat (pullback.snd f T.hom))

/-- The condition is open on the base: for every class $c$ of $X_T$ there is an open
$U \subseteq T$ such that the pullback of $c$ along $g : T' \to T$ satisfies the condition if and
only if $g$ maps into $U$. -/
theorem exists_opens_isCohomologyClass_iff (θ : DCAG.Picard.ofScheme X) (T : Over S)
    (c : DCAG.Picard.ofScheme (bc f T)) :
    ∃ U : T.left.Opens, ∀ (T' : Over S) (g : T' ⟶ T),
      IsCohomologyClass f θ T' (DCAG.Picard.schemePullbackClass (bcMap f g) c) ↔
        Set.range g.left ⊆ (U : Set T.left) := by
  obtain ⟨U, hU⟩ := exists_opens_factorsThrough_iff_of_isInvertible
    (bcProj f T) (finitePresentation_bcProj f T) _
    (DCAG.Picard.picardRepresentative _
      (c + DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ)).property
  refine ⟨U, fun T' g ↦ ?_⟩
  rw [isCohomologyClass_bcMap_iff, ← hU g.left (bcProj f T') (bcMap f g)
    (bcMap_isPullback_proj f g)]
  constructor
  · rintro ⟨h, hh⟩
    rw [← hh, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact (Set.image_subset_range _ _).trans (by simp)
  · exact fun hr ↦ ⟨IsOpenImmersion.lift U.ι g.left (by simpa using hr),
      IsOpenImmersion.lift_fac _ _ _⟩

variable {f} in
/-- The condition is stable under pullback along morphisms $T' \to T$. -/
theorem IsCohomologyClass.schemePullbackClass_bcMap {θ : DCAG.Picard.ofScheme X} {T T' : Over S}
    {c : DCAG.Picard.ofScheme (bc f T)} (hc : IsCohomologyClass f θ T c) (g : T' ⟶ T) :
    IsCohomologyClass f θ T' (DCAG.Picard.schemePullbackClass (bcMap f g) c) := by
  obtain ⟨U, hU⟩ := exists_opens_isCohomologyClass_iff f θ T c
  have h := hU T (𝟙 T)
  rw [bcMap_id, DCAG.Picard.schemePullbackClass_id] at h
  exact (hU T' g).2 fun _ ⟨z, hz⟩ ↦ hz ▸ h.1 hc ⟨g.left z, rfl⟩

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The subfunctor of $\operatorname{Pic}_{X/S,\sigma}$ of the rigidified classes $x$ of $X_T$ for
which $Rf_{T,*}$ of $x + \operatorname{pr}_X^*\theta$ is an invertible module placed in degree
zero. For $\theta = 0$ it is the subfunctor of [Stacks, Tag 0B9V]. -/
def cohomologySubfunctor (θ : DCAG.Picard.ofScheme X) :
    Subfunctor (functor f σ hσ ⋙ forget GrpCat) where
  obj T := {x | IsCohomologyClass f θ T.unop (classOfElt f σ hσ x)}
  map {T T'} g x hx := by
    have h := IsCohomologyClass.schemePullbackClass_bcMap hx g.unop
    rw [← functor_map_val] at h
    exact h

/-- An element lies in `cohomologySubfunctor` if and only if its class satisfies the
condition. -/
theorem mem_cohomologySubfunctor_iff (θ : DCAG.Picard.ofScheme X) {T : Over S}
    (x : (functor f σ hσ ⋙ forget GrpCat).obj (op T)) :
    x ∈ (cohomologySubfunctor f σ hσ θ).obj (op T) ↔
      IsCohomologyClass f θ T (classOfElt f σ hσ x) :=
  Iff.rfl

/-- The subfunctor `cohomologySubfunctor` is open. -/
theorem isOpenSubfunctor_cohomologySubfunctor (θ : DCAG.Picard.ofScheme X) :
    IsOpenSubfunctor (cohomologySubfunctor f σ hσ θ) := by
  intro T x
  obtain ⟨U, hU⟩ := exists_opens_isCohomologyClass_iff f θ T (classOfElt f σ hσ x)
  exact ⟨U, fun T' g ↦ by rw [mem_cohomologySubfunctor_iff, functor_map_val, hU]⟩

end Open

end DCAG.RigidifiedPicard

end
