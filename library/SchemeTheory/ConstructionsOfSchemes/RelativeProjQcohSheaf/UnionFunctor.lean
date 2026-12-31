/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentAlgebraCongr
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentComposition

/-!
# The functor `F`

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  The pullback of
quadruples makes `T ↦ F(T)` a functor from schemes to sets.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.functor`: the functor.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pieceIso_hom_eq_laurentPullback`: the two
  constructions of `g^*(L^{⊗ n}) ≅ (g^*L)^{⊗ n}` agree.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_pullback_id` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_pullback_comp`: the
  pullback of a quadruple along the identity and along a composite.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.pullback_id` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.pullback_comp`: the pullback on `F` is functorial.

## References

* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T'' T' T S : Scheme.{u}}

section PieceIso

variable (k : T' ⟶ T) (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The morphisms `k^*(L^{⊗ n}) ⟶ (k^*L)^{⊗ n}` are compatible with `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`.
-/
theorem laurentPullback_succIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ laurentPullback k L (n + 1) =
      pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫
        (laurentPullback k L n ▷ pullbackModule k L) ≫
          (succIso (pullbackModule k L) n).hom :=
  (mapTensorPowerIso_tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T)
      T'.toRingedSpace.presheaf (isSheafStruct T') (pullbackFunctor (ringedSpaceHom k)) L
      (DCAG.TensorPowerPullback.tensorFactorComparison (ringedSpaceHom k) L)
      (DCAG.TensorPowerPullback.pullbackUnitSheafIso (ringedSpaceHom k)) n).trans
    (congrArg
      (fun z ↦ pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫ z ≫
        (succIso (pullbackModule k L) n).hom)
      (tensorRight_map (laurentPullback k L n) (pullbackModule k L)))

/-- The morphisms `pieceIso` and `laurentPullback` agree in degree `n`. -/
private abbrev PieceIsoEq (n : ℤ) : Prop :=
  (pieceIso k L n).hom = laurentPullback k L n

/-- If `pieceIso` and `laurentPullback` agree in degree `n`, they agree in degree `n + 1`. -/
private theorem pieceIsoEq_succ {n : ℤ} (h : PieceIsoEq k L n) : PieceIsoEq k L (n + 1) := by
  refine (Iso.cancel_iso_hom_left
    ((pullbackFunctor (ringedSpaceHom k)).mapIso (succIso L n)) _ _).mp ?_
  change (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ _ =
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ _
  rw [pieceIso_succIso, laurentPullback_succIso, h]

/-- If `pieceIso` and `laurentPullback` agree in degree `n + 1`, they agree in degree `n`. -/
private theorem pieceIsoEq_of_succ {n : ℤ} (h : PieceIsoEq k L (n + 1)) : PieceIsoEq k L n := by
  have h2 : (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
        (pieceIso k L (n + 1)).hom =
      (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
        laurentPullback k L (n + 1) :=
    congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ z) h
  rw [pieceIso_succIso, laurentPullback_succIso] at h2
  have h3 := (Iso.cancel_iso_hom_left (asIso (pullbackTensorComparison (ringedSpaceHom k)
    ((laurent L).piece n) L)) _ _).mp h2
  have h4 := (Iso.cancel_iso_hom_right _ _ (succIso (pullbackModule k L) n)).mp h3
  refine ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨T'.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ T'.toRingedSpace.presheaf
      (forget₂ CommRingCat RingCat) (isSheafStruct T')⟩).flip.obj
        (pullbackModule k L)).map_injective ?_
  exact (bridge_tensorRight T'.toRingedSpace.presheaf (isSheafStruct T')
      (pieceIso k L n).hom (pullbackModule k L)).trans
    (h4.trans (bridge_tensorRight T'.toRingedSpace.presheaf (isSheafStruct T')
      (laurentPullback k L n) (pullbackModule k L)).symm)

/-- The two isomorphisms `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}`, `pieceIso` and `laurentPullback`, agree. -/
theorem pieceIso_hom_eq_laurentPullback (n : ℤ) :
    (pieceIso k L n).hom = laurentPullback k L n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => exact pieceIsoEq_succ k L ih
  | pred i ih => exact pieceIsoEq_of_succ k L (n := -(i : ℤ) - 1) (by rwa [sub_add_cancel])

end PieceIso

/-- The morphisms `g^*(L^{⊗ n}) ⟶ (g^*L)^{⊗ n}` for `g`, for `g'` and for `g' ≫ g` are compatible.
-/
theorem laurentPullback_comp (g : T' ⟶ T) (g' : T'' ⟶ T')
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom g')).map (laurentPullback g L n) ≫
        laurentPullback g' (pullbackModule g L) n ≫ (congrIso (compCmp g' g L) n).hom =
      (compCmp g' g ((laurent L).piece n)).hom ≫ laurentPullback (g' ≫ g) L n := by
  rw [← pieceIso_hom_eq_laurentPullback, ← pieceIso_hom_eq_laurentPullback,
    ← pieceIso_hom_eq_laurentPullback]
  exact Eq.symm (pieceIso_comp g' g L n)

/-- The morphism `(k' ≫ k)^*M ⟶ k'^*k^*M` is the inverse of `compCmp`. -/
theorem compComparison_eq_compCmp_inv (k' : T'' ⟶ T') (k : T' ⟶ T)
    (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) :
    compComparison k' k M = (compCmp k' k M).inv := by
  refine pullback_hom_ext (ringedSpaceHom (k' ≫ k)) (fun U m ↦ ?_)
  exact (DCAG.PullbackCompMonoidal.comparison_pullbackUnit (ringedSpaceHom k)
      (ringedSpaceHom k') M U m).trans
    (pullbackCompIso_app_inv_pullbackUnit (ringedSpaceHom k') (ringedSpaceHom k) M U m).symm

/-- The composite of `(k' ≫ k)^*M ⟶ k'^*k^*M` and `compCmp` is the identity. -/
theorem compComparison_comp_compCmp (k' : T'' ⟶ T') (k : T' ⟶ T)
    (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) :
    compComparison k' k M ≫ (compCmp k' k M).hom =
      CategoryStruct.id ((pullbackFunctor (ringedSpaceHom (k' ≫ k))).obj M) := by
  rw [compComparison_eq_compCmp_inv, Iso.inv_hom_id]

/-- The composite of `(𝟙 T ≫ f)^*M ⟶ (𝟙 T)^*f^*M` and `(𝟙 T)^* ≅ 𝟭` is the identity. -/
theorem compComparison_id (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    compComparison (𝟙 T) f M ≫
        (pullbackIdIso T.toRingedSpace).hom.app
          ((pullbackFunctor (ringedSpaceHom f)).obj M) =
      CategoryStruct.id ((pullbackFunctor (ringedSpaceHom f)).obj M) := by
  refine pullback_hom_ext (ringedSpaceHom f) (fun U m ↦ ?_)
  exact (congrArg
    (fun z ↦ ((pullbackIdIso T.toRingedSpace).hom.app
      ((pullbackFunctor (ringedSpaceHom f)).obj M)).val.app
        ((opensMap (ringedSpaceHom f)).op.obj U) z)
    (DCAG.PullbackCompMonoidal.comparison_pullbackUnit (ringedSpaceHom f)
      (ringedSpaceHom (𝟙 T)) M U m)).trans
    (pullbackIdIso_hom_app_pullbackUnit T.toRingedSpace
      ((pullbackFunctor (ringedSpaceHom f)).obj M) ((opensMap (ringedSpaceHom f)).op.obj U)
      (pullbackUnit (ringedSpaceHom f) M U m))

/-- The comparisons of iterated pullbacks along morphisms of ringed spaces are associative. -/
private theorem modulePullbackComparison_assoc {X X' X'' X''' : RingedSpace.{u, u}}
    (f : X' ⟶ X) (g : X'' ⟶ X') (h : X''' ⟶ X'')
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    DCAG.Sheaves.RingedSpaceDifferentials.modulePullbackComparison f (h ≫ g) M ≫
        DCAG.Sheaves.RingedSpaceDifferentials.modulePullbackComparison g h
          ((modulePullback f).obj M) =
      DCAG.Sheaves.RingedSpaceDifferentials.modulePullbackComparison (g ≫ f) h M ≫
        (modulePullback h).map
          (DCAG.Sheaves.RingedSpaceDifferentials.modulePullbackComparison f g M) := by
  simp only [← DCAG.PullbackPseudofunctor.modulePullbackCompIso_hom_app]
  exact DCAG.PullbackPseudofunctor.modulePullbackCompIso_assoc f g h M

/-- The two morphisms from `(g' ≫ g ≫ f)^*M` to `g'^*g^*f^*M` agree. -/
theorem compComparison_assoc (g' : T'' ⟶ T') (g : T' ⟶ T) (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    compComparison (g' ≫ g) f M ≫
        compComparison g' g ((pullbackFunctor (ringedSpaceHom f)).obj M) =
      compComparison g' (g ≫ f) M ≫
        (pullbackFunctor (ringedSpaceHom g')).map (compComparison g f M) :=
  modulePullbackComparison_assoc (ringedSpaceHom f) (ringedSpaceHom g) (ringedSpaceHom g') M

/-- The composite of the comparisons `(g' ≫ g ≫ f)^*M ⟶ g'^*g^*f^*M ≅ (g' ≫ g)^*f^*M` is the
comparison for `g' ≫ g` and `f`. -/
private theorem compComparison_comp_map_comp_compCmp (g : T' ⟶ T) (g' : T'' ⟶ T') (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    compComparison g' (g ≫ f) M ≫
      (pullbackFunctor (ringedSpaceHom g')).map (compComparison g f M) ≫
        (compCmp g' g ((pullbackFunctor (ringedSpaceHom f)).obj M)).hom =
    compComparison (g' ≫ g) f M :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z ↦ z ≫ (compCmp g' g
          ((pullbackFunctor (ringedSpaceHom f)).obj M)).hom)
        (compComparison_assoc g' g f M).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun z ↦ compComparison (g' ≫ g) f M ≫ z)
            (compComparison_comp_compCmp g' g
              ((pullbackFunctor (ringedSpaceHom f)).obj M))).trans
          (Category.comp_id _))))

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The pullback of `ψ` along the identity is `ψ`, up to `(𝟙 T)^*L ≅ L`. -/
theorem pullbackApp_id (ψ : Twisting f A d L) (n : ℤ) :
    ψ.pullbackApp (𝟙 T) n ≫ (congrIso (idCmp L) n).hom = ψ.app n := by
  have hp : laurentPullback (𝟙 T) L n ≫ (congrIso (idCmp L) n).hom =
      (pullbackIdIso T.toRingedSpace).hom.app ((laurent L).piece n) :=
    (congrArg (fun z ↦ z ≫ (congrIso (idCmp L) n).hom)
        (pieceIso_hom_eq_laurentPullback (𝟙 T) L n)).symm.trans (pieceIso_id L n)
  have hnat : (pullbackFunctor (ringedSpaceHom (𝟙 T))).map (ψ.app n) ≫
        (pullbackIdIso T.toRingedSpace).hom.app ((laurent L).piece n) =
      (pullbackIdIso T.toRingedSpace).hom.app
          ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (n * d))) ≫ ψ.app n :=
    (pullbackIdIso T.toRingedSpace).hom.naturality (ψ.app n)
  have key : (compComparison (𝟙 T) f (A.piece (n * d)) ≫
        (pullbackFunctor (ringedSpaceHom (𝟙 T))).map (ψ.app n) ≫
          laurentPullback (𝟙 T) L n) ≫ (congrIso (idCmp L) n).hom = ψ.app n := by
    simp only [Category.assoc]
    rw [hp, hnat]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z ↦ z ≫ ψ.app n)
        (compComparison_id f (A.piece (n * d)))).trans (Category.id_comp (ψ.app n)))
  exact key

/-- The pullback of `ψ` along `g` and then along `g'` is that along `g' ≫ g`, up to
`g'^*g^*L ≅ (g' ≫ g)^*L`. -/
theorem pullbackApp_comp (ψ : Twisting f A d L) (g : T' ⟶ T) (g' : T'' ⟶ T') (n : ℤ) :
    (ψ.pullback g).pullbackApp g' n ≫ (congrIso (compCmp g' g L) n).hom =
      ψ.pullbackApp (g' ≫ g) n := by
  have hpc := laurentPullback_comp g g' L n
  have hassoc := compComparison_comp_map_comp_compCmp g g' f (A.piece (n * d))
  have hnat : (pullbackFunctor (ringedSpaceHom g')).map
          ((pullbackFunctor (ringedSpaceHom g)).map (ψ.app n)) ≫
        (compCmp g' g ((laurent L).piece n)).hom =
      (compCmp g' g ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (n * d)))).hom ≫
        (pullbackFunctor (ringedSpaceHom (g' ≫ g))).map (ψ.app n) :=
    compCmp_naturality g' g (ψ.app n)
  have key : (compComparison g' (g ≫ f) (A.piece (n * d)) ≫
        (pullbackFunctor (ringedSpaceHom g')).map
            (compComparison g f (A.piece (n * d)) ≫
              (pullbackFunctor (ringedSpaceHom g)).map (ψ.app n) ≫ laurentPullback g L n) ≫
          laurentPullback g' (pullbackModule g L) n) ≫ (congrIso (compCmp g' g L) n).hom =
      compComparison (g' ≫ g) f (A.piece (n * d)) ≫
        (pullbackFunctor (ringedSpaceHom (g' ≫ g))).map (ψ.app n) ≫
          laurentPullback (g' ≫ g) L n := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hpc, reassoc_of% hnat]
    exact (reassoc_of% hassoc) _
  exact key

end Twisting

namespace Quadruple

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- The pullback of a quadruple along the identity is strictly equivalent to the quadruple. -/
@[stacks 01NS "pullback along the identity"]
theorem strictlyEquivalent_pullback_id (P : Quadruple f A d) :
    StrictlyEquivalent (P.pullback (𝟙 T)) P :=
  (strictlyEquivalent_iff_exists_hom _ _).mpr
    ⟨laurentCongrIso (idCmp P.L), fun n ↦ Twisting.pullbackApp_id P.twisting n⟩

/-- The pullback of a quadruple along `g` and then along `g'` is strictly equivalent to that along
`g' ≫ g`. -/
@[stacks 01NS "pullback along a composite"]
theorem strictlyEquivalent_pullback_comp (P : Quadruple f A d) (g : T' ⟶ T) (g' : T'' ⟶ T') :
    StrictlyEquivalent ((P.pullback g).pullback g') (P.pullback (g' ≫ g)) :=
  (strictlyEquivalent_iff_exists_hom _ _).mpr
    ⟨laurentCongrIso (compCmp g' g P.L), fun n ↦ Twisting.pullbackApp_comp P.twisting g g' n⟩

end Quadruple

variable {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

/-- The map `F_d(T) → F_d(T'')` of a composite is the composite of the maps. -/
theorem Fd.pullback_comp {d : ℤ} (g : T' ⟶ T) (g' : T'' ⟶ T') (ξ : Fd A d T) :
    Fd.pullback (g' ≫ g) ξ = Fd.pullback g' (Fd.pullback g ξ) := by
  obtain ⟨f, ⟨P⟩⟩ := ξ
  exact ((Fd.mk_eq_mk_iff _ _).mpr (Quadruple.strictlyEquivalent_pullback_comp P g g')).symm

/-- The map `F(T) → F(T)` of the identity is the identity. -/
theorem F.pullback_id (ξ : F A T) : F.pullback (𝟙 T) ξ = ξ := by
  obtain ⟨f, ⟨x⟩⟩ := ξ
  exact F.mk_eq_mk_of_strictlyEquivalent x.1.2 (Quadruple.strictlyEquivalent_pullback_id x.2)

/-- The map `F(T) → F(T'')` of a composite is the composite of the maps. -/
theorem F.pullback_comp (g : T' ⟶ T) (g' : T'' ⟶ T') (ξ : F A T) :
    F.pullback (g' ≫ g) ξ = F.pullback g' (F.pullback g ξ) := by
  obtain ⟨f, ⟨x⟩⟩ := ξ
  exact (F.mk_eq_mk_of_strictlyEquivalent x.1.2
    (Quadruple.strictlyEquivalent_pullback_comp x.2 g g')).symm

/-- The functor `T ↦ F(T)` from schemes to sets.  It is that of [Stacks, Tag 01NX] on quasi-compact
schemes; for all schemes see `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.limFunctor`. -/
def F.functor (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) :
    Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj T := F A T.unop
  map φ := TypeCat.ofHom (F.pullback (A := A) φ.unop)
  map_id _ := TypeCat.homEquiv.injective (funext fun ξ ↦ F.pullback_id ξ)
  map_comp φ χ :=
    TypeCat.homEquiv.injective (funext fun ξ ↦ F.pullback_comp φ.unop χ.unop ξ)

/-- The value of `F.functor A` at `T` is `F(T)`. -/
@[simp] theorem F.functor_obj
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
    (T : Scheme.{u}ᵒᵖ) : (F.functor A).obj T = F A T.unop := rfl

/-- The functor `F.functor A` acts on morphisms by pullback. -/
theorem F.functor_map
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
    {X Y : Scheme.{u}ᵒᵖ} (φ : X ⟶ Y) (ξ : F A X.unop) :
    (F.functor A).map φ ξ = F.pullback φ.unop ξ := rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
