/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris

/-!
# The comparison maps from the extension by zero of the intersection

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces and `P = U ×_X V`.
The morphism `P ⟶ X` factors through `U` and through `V`, which gives maps `j_{P!}F|_P ⟶ j_{U!}F|_U`
and `j_{P!}F|_P ⟶ j_{V!}F|_V` that are compatible with the counits.

## Main definitions

* `CategoryTheory.Adjunction.factorLeftAdjointComparison`: for `R ⋙ Q ≅ T` and left adjoints `L ⊣ T`
  and `L' ⊣ R`, the map `T ⋙ L ⟶ R ⋙ L'`.
* `AlgebraicGeometry.Space.etaleModulePullbackFactorIso`: the restriction along a composite of étale
  morphisms is the composite of the restrictions.
* `AlgebraicGeometry.Space.edsShriekOpenComparison`,
  `AlgebraicGeometry.Space.edsShriekEtaleComparison`: the two comparison maps of an elementary
  distinguished square.

## Main results

* `AlgebraicGeometry.Space.zero_edsShriekMayerVietoris`: the Mayer–Vietoris sequence of extensions
  by zero is a complex.

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace CategoryTheory

section FactorComparison

variable {A : Type u₁} [Category.{v₁} A] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] (R : A ⥤ D) (Q : D ⥤ E) (T : A ⥤ E) (e : R ⋙ Q ≅ T) {L : E ⥤ A}
  {L' : D ⥤ A}

/-- For `e : R ⋙ Q ≅ T` and `L' ⊣ R`, the transformation `T ⟶ (R ⋙ L') ⋙ T` that the unit of
`L' ⊣ R` induces. -/
def Adjunction.factorUnit (adj' : L' ⊣ R) : T ⟶ (R ⋙ L') ⋙ T :=
  e.inv ≫
    Functor.whiskerLeft R ((Functor.leftUnitor Q).inv ≫
      Functor.whiskerRight adj'.unit Q ≫
      (Functor.associator L' R Q).hom ≫ Functor.whiskerLeft L' e.hom) ≫
    (Functor.associator R L' T).inv

/-- For `e : R ⋙ Q ≅ T` and left adjoints `L ⊣ T` and `L' ⊣ R`, the transformation `T ⋙ L ⟶ R ⋙ L'`
that corresponds to `Adjunction.factorUnit` under `L ⊣ T`. -/
def Adjunction.factorLeftAdjointComparison (adj : L ⊣ T) (adj' : L' ⊣ R) :
    T ⋙ L ⟶ R ⋙ L' :=
  ((adj.whiskerRight A).homEquiv T (R ⋙ L')).symm (Adjunction.factorUnit R Q T e adj')

/-- The comparison `T ⋙ L ⟶ R ⋙ L'` followed by the counit of `L' ⊣ R` is the counit of `L ⊣ T`. -/
theorem Adjunction.factorLeftAdjointComparison_comp_counit (adj : L ⊣ T) (adj' : L' ⊣ R) :
    Adjunction.factorLeftAdjointComparison R Q T e adj adj' ≫ adj'.counit = adj.counit := by
  rw [Adjunction.factorLeftAdjointComparison]
  apply ((adj.whiskerRight A).homEquiv T (𝟭 A)).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  ext M
  dsimp [Adjunction.factorUnit]
  simp only [id_comp, comp_id, assoc]
  have hnat := e.hom.naturality (adj'.counit.app M)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
  rw [← hnat, ← assoc (Q.map _), ← Q.map_comp, adj'.right_triangle_components, Q.map_id,
    id_comp, e.inv_hom_id_app]
  simp [Adjunction.homEquiv, Adjunction.whiskerRight]

end FactorComparison

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Factor

variable {X Y Z : AlgebraicSpaces B S hS}

/-- For étale morphisms with `f ≫ g = k`, the restriction of modules along `g` followed by that
along `f` is the restriction along `k`. -/
def etaleModulePullbackFactorIso (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsEtale B S hS f.hom)
    (hg : IsEtale B S hS g.hom) {k : X ⟶ Z} (hk : f ≫ g = k)
    (hk' : IsEtale B S hS k.hom) :
    etaleModulePullback.{u, u} B S hS g hg ⋙ etaleModulePullback.{u, u} B S hS f hf ≅
      etaleModulePullback.{u, u} B S hS k hk' := by
  subst hk
  exact Functor.isoWhiskerRight (modulePullbackIsoEtaleModulePullback B S hS g hg).symm
        (etaleModulePullback.{u, u} B S hS f hf) ≪≫
      Functor.isoWhiskerLeft (modulePullback B S hS g)
        (modulePullbackIsoEtaleModulePullback B S hS f hf).symm ≪≫
      modulePullbackCompIso B S hS f g ≪≫
      modulePullbackIsoEtaleModulePullback B S hS (f ≫ g) hk'

end Factor

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The morphism `U ×_X V ⟶ X` is the composite through `U`. -/
theorem edsFst_comp_edsOpenHom :
    edsFst B S hS hsq ≫ edsOpenHom B S hS hsq = edsInterHom B S hS hsq :=
  rfl

/-- The morphism `U ×_X V ⟶ X` is the composite through `V`. -/
theorem edsSnd_comp_edsEtaleHom :
    edsSnd B S hS hsq ≫ edsEtaleHom B S hS hsq = edsInterHom B S hS hsq :=
  (isPullback_edsInter B S hS hsq).w.symm

/-- The restriction to `U` followed by that to `U ×_X V` is the restriction to `U ×_X V`. -/
def edsFactorIsoOpen :
    etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) ⋙
        etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq) ≅
      etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) :=
  etaleModulePullbackFactorIso B S hS (edsFst B S hS hsq) (edsOpenHom B S hS hsq)
    (isEtale_edsFst B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
    (edsFst_comp_edsOpenHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)

/-- The restriction to `V` followed by that to `U ×_X V` is the restriction to `U ×_X V`. -/
def edsFactorIsoEtale :
    etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⋙
        etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) ≅
      etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) :=
  etaleModulePullbackFactorIso B S hS (edsSnd B S hS hsq) (edsEtaleHom B S hS hsq)
    (isEtale_edsSnd B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
    (edsSnd_comp_edsEtaleHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)

variable
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))

/-- The comparison `j_{P!}(F|_P) ⟶ j_{U!}(F|_U)` for `P = U ×_X V`. -/
def edsShriekOpenComparison :
    etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
      etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) ⋙ shriekU :=
  Adjunction.factorLeftAdjointComparison _ _ _ (edsFactorIsoOpen B S hS hsq) adjP adjU

/-- The comparison `j_{P!}(F|_P) ⟶ j_{V!}(F|_V)` for `P = U ×_X V`. -/
def edsShriekEtaleComparison :
    etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
      etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⋙ shriekV :=
  Adjunction.factorLeftAdjointComparison _ _ _ (edsFactorIsoEtale B S hS hsq) adjP adjV

/-- The comparison `j_{P!}(F|_P) ⟶ j_{U!}(F|_U)` followed by the counit is the counit of `P`. -/
theorem edsShriekOpenComparison_comp_counit :
    edsShriekOpenComparison B S hS hsq adjU adjP ≫ adjU.counit = adjP.counit :=
  Adjunction.factorLeftAdjointComparison_comp_counit _ _ _ _ adjP adjU

/-- The comparison `j_{P!}(F|_P) ⟶ j_{V!}(F|_V)` followed by the counit is the counit of `P`. -/
theorem edsShriekEtaleComparison_comp_counit :
    edsShriekEtaleComparison B S hS hsq adjV adjP ≫ adjV.counit = adjP.counit :=
  Adjunction.factorLeftAdjointComparison_comp_counit _ _ _ _ adjP adjV

section Complex

variable [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sequence `j_{P!}F|_P ⟶ j_{U!}F|_U ⊕ j_{V!}F|_V ⟶ F`, with the difference of the comparisons
and the sum of the counits, is a complex. -/
theorem zero_edsShriekMayerVietoris (F : Modules.{u, u} B S hS W.1 W.2) :
    biprod.lift ((edsShriekOpenComparison B S hS hsq adjU adjP).app F)
        (-((edsShriekEtaleComparison B S hS hsq adjV adjP).app F)) ≫
      biprod.desc (adjU.counit.app F) (adjV.counit.app F) = 0 := by
  have hU := NatTrans.congr_app
    (edsShriekOpenComparison_comp_counit B S hS hsq adjU adjP) F
  have hV := NatTrans.congr_app
    (edsShriekEtaleComparison_comp_counit B S hS hsq adjV adjP) F
  dsimp only [NatTrans.comp_app] at hU hV
  simp only [biprod.lift_desc, Preadditive.neg_comp, hU, hV, add_neg_cancel]

end Complex

end Square

end AlgebraicGeometry.Space
