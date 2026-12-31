/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeDominating/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Full
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.Directedness

/-!
# Two subalgebras of finite type lie in a third

Let `A` be a quasi-coherent sheaf of algebras on a scheme `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.FiniteTypeDominating.relativeSpecOver`: the relative spectrum of `A`, over
  `X`.
* `DCAG.AlgebraicGeometry.FiniteTypeDominating.overHomOfSheafHom`: the morphism of relative spectra
  given by a morphism of sheaves of algebras.
* `DCAG.AlgebraicGeometry.FiniteTypeDominating.joinOver`: the fibre product of two relative spectra.

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeDominating.exists_dominating`: two morphisms to `A` from
  quasi-coherent sheaves of algebras of finite type factor through one from such a sheaf.
* `DCAG.AlgebraicGeometry.FiniteTypeDominating.exists_join`: two quasi-coherent subalgebras of
  finite type of `A` lie in a third.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeDominating

/-- The sheaf of algebras of an affine morphism that is locally of finite type is of finite type. -/
@[ega "I 6.3.3" "more general", ega "IV 1.3.6" "more general"]
theorem isFiniteType_pushforwardAlgebra {W X : Scheme.{u}} (g : W ⟶ X) [IsAffineHom g]
    [LocallyOfFiniteType g] : AlgebraSheaf.IsFiniteType (pushforwardAlgebra g) := by
  intro U hU
  have h : RingHom.FiniteType (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) g ‹_› ⟨U, hU⟩
      ⟨g ⁻¹ᵁ U, hU.preimage g⟩ le_rfl
  rwa [Scheme.Hom.appLE_eq_app] at h

/-- The restriction map between two affine opens of a scheme is of finite type. -/
theorem finiteType_presheaf_map {W : Scheme.{u}} {U V : W.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ U) :
    RingHom.FiniteType (W.presheaf.map (homOfLE e).op).hom := by
  have h : RingHom.FiniteType (Scheme.Hom.appLE (𝟙 W) U V e).hom :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (𝟙 W) inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e
  have h2 : Scheme.Hom.appLE (𝟙 W) U V e = W.presheaf.map (homOfLE e).op :=
    Category.id_comp _
  rwa [h2] at h

/-- An affine morphism whose sheaf of algebras is of finite type is locally of finite type. -/
theorem locallyOfFiniteType_of_isFiniteType_pushforwardAlgebra {W X : Scheme.{u}} (g : W ⟶ X)
    [IsAffineHom g] (h : AlgebraSheaf.IsFiniteType (pushforwardAlgebra g)) :
    LocallyOfFiniteType g := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)]
  intro U V e
  exact (finiteType_presheaf_map (U.2.preimage g) V.2 e).comp (h U.1 U.2)

variable {X : Scheme.{u}}

/-- The relative spectrum of a quasi-coherent sheaf of algebras, as an object over `X`. -/
@[sga "3 I 4.2" "partial"]
def relativeSpecOver (A : AlgebraSheaf X) [AlgebraSheaf.IsQuasicoherent A] : Over X :=
  Over.mk (relativeSpecToBase A)

/-- The structure morphism of the relative spectrum is affine. -/
instance isAffineHom_relativeSpecOver (A : AlgebraSheaf X)
    [AlgebraSheaf.IsQuasicoherent A] : IsAffineHom (relativeSpecOver A).hom :=
  isAffineHom_relativeSpecToBase A

/-- The sheaf of algebras of the relative spectrum of `A` is isomorphic to `A`. -/
def relativeSpecOverIso (A : AlgebraSheaf X) [AlgebraSheaf.IsQuasicoherent A] :
    pushforwardAlgebra (relativeSpecOver A).hom ≅ A :=
  pushforwardAlgebraIso A

/-- The relative spectrum of a sheaf of algebras of finite type is locally of finite type. -/
theorem locallyOfFiniteType_relativeSpecOver (A : AlgebraSheaf X)
    [AlgebraSheaf.IsQuasicoherent A] (hA : AlgebraSheaf.IsFiniteType A) :
    LocallyOfFiniteType (relativeSpecOver A).hom :=
  locallyOfFiniteType_of_isFiniteType_pushforwardAlgebra _
    (FiniteTypeSubalgebras.isFiniteType_of_iso (relativeSpecOverIso A).symm hA)

/-- The morphism of relative spectra given by a morphism of quasi-coherent sheaves of algebras. -/
def overHomOfSheafHom {A S : AlgebraSheaf X} [AlgebraSheaf.IsQuasicoherent A]
    [AlgebraSheaf.IsQuasicoherent S] (s : S ⟶ A) :
    relativeSpecOver A ⟶ relativeSpecOver S :=
  overHomOfAlgebraHom ((relativeSpecOverIso S).hom ≫ s ≫ (relativeSpecOverIso A).inv)

/-- The morphism `overHomOfSheafHom s` gives back `s` on sheaves of algebras. -/
theorem pushforwardAlgebraMap_overHomOfSheafHom {A S : AlgebraSheaf X}
    [AlgebraSheaf.IsQuasicoherent A] [AlgebraSheaf.IsQuasicoherent S] (s : S ⟶ A) :
    pushforwardAlgebraMap (overHomOfSheafHom s)
      = (relativeSpecOverIso S).hom ≫ s ≫ (relativeSpecOverIso A).inv :=
  pushforwardAlgebraMap_overHomOfAlgebraHom _

variable (S T : AlgebraSheaf X) [AlgebraSheaf.IsQuasicoherent S] [AlgebraSheaf.IsQuasicoherent T]

/-- The fibre product of the relative spectra of `S` and `T`, as an object over `X`. -/
def joinOver : Over X :=
  Over.mk (pullback.fst (relativeSpecOver S).hom (relativeSpecOver T).hom ≫
    (relativeSpecOver S).hom)

/-- The structure morphism of `joinOver S T` is affine. -/
instance isAffineHom_joinOver : IsAffineHom (joinOver S T).hom :=
  haveI : IsAffineHom (pullback.fst (relativeSpecOver S).hom (relativeSpecOver T).hom) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (relativeSpecOver S).hom (relativeSpecOver T).hom).flip
      inferInstance
  inferInstanceAs (IsAffineHom (pullback.fst (relativeSpecOver S).hom (relativeSpecOver T).hom ≫
    (relativeSpecOver S).hom))

/-- If `S` and `T` are of finite type, then `joinOver S T` is locally of finite type. -/
theorem locallyOfFiniteType_joinOver (hS : AlgebraSheaf.IsFiniteType S)
    (hT : AlgebraSheaf.IsFiniteType T) : LocallyOfFiniteType (joinOver S T).hom :=
  have := locallyOfFiniteType_relativeSpecOver S hS
  have := locallyOfFiniteType_relativeSpecOver T hT
  inferInstanceAs (LocallyOfFiniteType
    (pullback.fst (relativeSpecOver S).hom (relativeSpecOver T).hom ≫ (relativeSpecOver S).hom))

/-- The first projection of `joinOver S T`. -/
def joinProj₁ : joinOver S T ⟶ relativeSpecOver S :=
  Over.homMk (pullback.fst _ _) rfl

/-- The second projection of `joinOver S T`. -/
def joinProj₂ : joinOver S T ⟶ relativeSpecOver T :=
  Over.homMk (pullback.snd _ _) pullback.condition.symm

variable {S T}

/-- The morphism from the relative spectrum of `A` to `joinOver S T` given by morphisms `S ⟶ A` and
`T ⟶ A`. -/
def joinLift {A : AlgebraSheaf X} [AlgebraSheaf.IsQuasicoherent A] (s : S ⟶ A) (t : T ⟶ A) :
    relativeSpecOver A ⟶ joinOver S T :=
  Over.homMk
    (pullback.lift (overHomOfSheafHom s).left (overHomOfSheafHom t).left
      ((Over.w (overHomOfSheafHom s)).trans (Over.w (overHomOfSheafHom t)).symm))
    (by
      change pullback.lift (overHomOfSheafHom s).left (overHomOfSheafHom t).left _ ≫
        (pullback.fst (relativeSpecOver S).hom (relativeSpecOver T).hom ≫
          (relativeSpecOver S).hom) = _
      rw [← Category.assoc, pullback.lift_fst]
      exact Over.w (overHomOfSheafHom s))

/-- The composite of `joinLift s t` and the first projection is the morphism given by `s`. -/
theorem joinLift_proj₁ {A : AlgebraSheaf X} [AlgebraSheaf.IsQuasicoherent A] (s : S ⟶ A)
    (t : T ⟶ A) : joinLift s t ≫ joinProj₁ S T = overHomOfSheafHom s := by
  ext
  exact pullback.lift_fst _ _ _

/-- The composite of `joinLift s t` and the second projection is the morphism given by `t`. -/
theorem joinLift_proj₂ {A : AlgebraSheaf X} [AlgebraSheaf.IsQuasicoherent A] (s : S ⟶ A)
    (t : T ⟶ A) : joinLift s t ≫ joinProj₂ S T = overHomOfSheafHom t := by
  ext
  exact pullback.lift_snd _ _ _

/-- If the morphism of relative spectra given by `s : S ⟶ A` factors through `OW` over `X`, then `s`
factors through the sheaf of algebras of `OW`. -/
theorem comp_eq_of_factor {A S : AlgebraSheaf X} [AlgebraSheaf.IsQuasicoherent A]
    [AlgebraSheaf.IsQuasicoherent S] (s : S ⟶ A) {OW : Over X} (q : OW ⟶ relativeSpecOver S)
    (lam : relativeSpecOver A ⟶ OW) (hl : lam ≫ q = overHomOfSheafHom s) :
    ((relativeSpecOverIso S).inv ≫ pushforwardAlgebraMap q) ≫
      (pushforwardAlgebraMap lam ≫ (relativeSpecOverIso A).hom) = s := by
  have key : pushforwardAlgebraMap q ≫ pushforwardAlgebraMap lam
      = (relativeSpecOverIso S).hom ≫ s ≫ (relativeSpecOverIso A).inv := by
    rw [← pushforwardAlgebraMap_comp, hl, pushforwardAlgebraMap_overHomOfSheafHom]
  rw [Category.assoc, ← Category.assoc (pushforwardAlgebraMap q), key]
  simp

/-- The sheaf of algebras of `joinOver S T` is quasi-coherent and of finite type if `S` and `T` are
of finite type. -/
private theorem isQuasicoherent_and_isFiniteType_pushforwardAlgebra_joinOver
    (hS : AlgebraSheaf.IsFiniteType S) (hT : AlgebraSheaf.IsFiniteType T) :
    AlgebraSheaf.IsQuasicoherent (pushforwardAlgebra (joinOver S T).hom) ∧
      AlgebraSheaf.IsFiniteType (pushforwardAlgebra (joinOver S T).hom) :=
  have := locallyOfFiniteType_joinOver S T hS hT
  ⟨isQuasicoherent_pushforwardAlgebra _, isFiniteType_pushforwardAlgebra _⟩

/-- Two morphisms `S ⟶ A` and `T ⟶ A` of quasi-coherent sheaves of algebras, with `S` and `T` of
finite type, factor through a morphism `C ⟶ A` with `C` quasi-coherent of finite type. -/
theorem exists_dominating (A S T : AlgebraSheaf X) (s : S ⟶ A) (t : T ⟶ A)
    (hA : AlgebraSheaf.IsQuasicoherent A)
    (hS : AlgebraSheaf.IsQuasicoherent S) (hSft : AlgebraSheaf.IsFiniteType S)
    (hT : AlgebraSheaf.IsQuasicoherent T) (hTft : AlgebraSheaf.IsFiniteType T) :
    ∃ (C : AlgebraSheaf X) (c : C ⟶ A), AlgebraSheaf.IsQuasicoherent C ∧
      AlgebraSheaf.IsFiniteType C ∧ (∃ u : S ⟶ C, u ≫ c = s) ∧ (∃ v : T ⟶ C, v ≫ c = t) := by
  obtain ⟨hq, hf⟩ := isQuasicoherent_and_isFiniteType_pushforwardAlgebra_joinOver hSft hTft
  refine ⟨pushforwardAlgebra (joinOver S T).hom,
    pushforwardAlgebraMap (joinLift s t) ≫ (relativeSpecOverIso A).hom, hq, hf, ?_, ?_⟩
  · exact ⟨_, comp_eq_of_factor s _ _ (joinLift_proj₁ s t)⟩
  · exact ⟨_, comp_eq_of_factor t _ _ (joinLift_proj₂ s t)⟩

/-- Two quasi-coherent subalgebras of finite type of a quasi-coherent sheaf of algebras lie in a
third. -/
theorem exists_join (A : AlgebraSheaf X)
    (hA : AlgebraSheaf.IsQuasicoherent A)
    (B C : FiniteTypeSubalgebras.FiniteTypeSubalgebra A) :
    ∃ D : FiniteTypeSubalgebras.FiniteTypeSubalgebra A, B.obj ≤ D.obj ∧ C.obj ≤ D.obj := by
  obtain ⟨E, c, hEqc, hEft, ⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    exists_dominating A _ _ B.obj.arrow C.obj.arrow hA B.property.1 B.property.2
      C.property.1 C.property.2
  refine ⟨FiniteTypeSubalgebras.ofImage c hEqc hA hEft, ?_, ?_⟩
  · exact Subobject.le_mk_of_comm (u ≫ factorThruImage c)
      (by rw [Category.assoc, image.fac, hu])
  · exact Subobject.le_mk_of_comm (v ≫ factorThruImage c)
      (by rw [Category.assoc, image.fac, hv])

end DCAG.AlgebraicGeometry.FiniteTypeDominating
