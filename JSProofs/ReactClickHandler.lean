import JSProofs.ReactClick
import JSProofs.ReactClickFire
import JSProofs.ReactOnClick

/-!
# `setN`'s premises carried to the handler (zippy docs/react-proofs.md)

`ClickPre`: `ReactClick.click_builtin`'s premises (`setN(n + 1)` for a click, from the hook's setter to the queued
microtask) but its fuel, as one structure (generated from its signature). `ClickPre.frame` carries them through a frame
that writes none of the bindings and properties they read, but the event's priority (`ReactDOMSharedInternals.p`) and
transition (`ReactSharedInternals.T`): discrete (2) and null at the end, the facts about the priority computed; the setter's and the internal's records
are one (react-dom's module record). For the handler of a dispatched click (`ReactClickFire`'s `hH`).
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs PropIs)

namespace ReactClickHandler

/-- `click_builtin`'s premises at `s`, but its fuel. -/
structure ClickPre (eng : Engine) (fn : BuiltinFn) (fo fL fR fD : ObjId) (d dL dR : FuncData) (s : State) (bG : HashMap JSStr Binding) (oG : Option EnvId) (bdI bdS bdE bdR bdL bdD : Binding) (I S : ObjId) (p ec : F64) (wp ep cp wt et ct : Bool) (dD : FuncData) (F Q : ObjId) (a : Value) (bdRP bdC : Binding) (fI : ObjId) (dI : FuncData) (Alt : ObjId) (aw ae ac : Bool) (fe fc xe xc rw re rc sw se sc : Bool) (fl al : F64) (fB : ObjId) (dB : FuncData) (cur : F64) (bdO : Binding) (fO : ObjId) (bdOb : BuiltinData) (fH fEU fGR fS fT : ObjId) (dH dEU dGR : FuncData) (bdH bdA bdQI bdUL bdN bdEU bdGR bdSU bdT : Binding) (A Rf Root : ObjId) (L c : F64) (lw le lc ow oe oc rw' re' rc' tw te tc nw ne nc : Bool) (v0 v1 v2 v3 : Value) (e0 e1 e2 e3 c0 c1 c2 c3 : Bool) (dS dT : FuncData) (k_bdW k_bdM k_bdX k_bdE : Binding) (k_fM k_fE : ObjId) (k_dM : FuncData) (k_dE : FuncData) (k_pl k_ec : F64) (k_pe k_pc k_ue k_uc k_ie k_ic k_we k_wc k_ce k_cw k_cc : Bool) (k_u k_i k_wv : Value) (k_bdF k_bdL k_bdMP k_bdD k_bdS k_bdQ : Binding) (k_fS k_fQ : ObjId) (k_dS : FuncData) (k_bQ : BuiltinData) (k_ne k_nw k_nc : Bool) : Prop where
  hlt : fo < s.heap.size
  hk : (s.objEntry fo).kind = .func d
  hcode : d.code = DSSGen.dispatchSetState_func
  hcls : d.isClassCtor = false
  hmode : d.thisMode = .strict
  hG : d.env < s.envs.size
  hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG)
  hGL : bG[JSStr.ofString "requestUpdateLane"]? = some bdL
  hGLv : bdL.value = some (.obj fL)
  hGD : bG[JSStr.ofString "dispatchSetStateInternal"]? = some bdD
  hGDv : bdD.value = some (.obj fD)
  hGI : bG[JSStr.ofString "ReactDOMSharedInternals"]? = some bdI
  hGIv : bdI.value = some (.obj I)
  hGS : bG[JSStr.ofString "ReactSharedInternals"]? = some bdS
  hGSv : bdS.value = some (.obj S)
  hGE : bG[JSStr.ofString "executionContext"]? = some bdE
  hGEv : bdE.value = some (.num ec)
  hGR : bG[JSStr.ofString "resolveUpdatePriority"]? = some bdR
  hGRv : bdR.value = some (.obj fR)
  hec : isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num (numberBinOp .bitAnd ec (F64.fin false 4503599627370496 (-51)))) = true
  hL : fL < s.heap.size
  hLk : (s.objEntry fL).kind = .func dL
  hLcode : dL.code = RULGen.requestUpdateLane_func
  hLcls : dL.isClassCtor = false
  hLmode : dL.thisMode = .strict
  hLenv : dL.env = d.env
  hR : fR < s.heap.size
  hRk : (s.objEntry fR).kind = .func dR
  hRcode : dR.code = RULGen.resolveUpdatePriority_func
  hRcls : dR.isClassCtor = false
  hRmode : dR.thisMode = .strict
  hRenv : dR.env = d.env
  hI : I < s.heap.size
  hIk : (s.objEntry I).kind.isPlain = true
  hIp : (s.objEntry I).props.get? (.str "p") = some (.data (.num p) wp ep cp)
  hp : isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num p) = false
  hS : S < s.heap.size
  hSk : (s.objEntry S).kind.isPlain = true
  hST : (s.objEntry S).props.get? (.str "T") = some (.data .null wt et ct)
  hD_lt : fD < s.heap.size
  hD_k : (s.objEntry fD).kind = .func dD
  hD_code : dD.code = DSSIGen.dispatchSetStateInternal_func
  hD_cls : dD.isClassCtor = false
  hD_mode : dD.thisMode = .strict
  hD_G : dD.env < s.envs.size
  hD_Ge : Scope.declLike? (s.envEntry dD.env) = some (bG, oG)
  hD_GI : bG[JSStr.ofString "isRenderPhaseUpdate"]? = some bdRP
  hD_GIv : bdRP.value = some (.obj fI)
  hD_I : fI < s.heap.size
  hD_Ik : (s.objEntry fI).kind = .func dI
  hD_Icode : dI.code = IRPUGen.isRenderPhaseUpdate_func
  hD_Icls : dI.isClassCtor = false
  hD_Imode : dI.thisMode = .strict
  hD_Ienv : dI.env = dD.env
  hD_GC : bG[JSStr.ofString "currentlyRenderingFiber"]? = some bdC
  hD_GCv : bdC.value = some .null
  hD_F : F < s.heap.size
  hD_Fk : (s.objEntry F).kind.isPlain = true
  hD_Fa : (s.objEntry F).props.get? (.str "alternate") = some (.data (.obj Alt) aw ae ac)
  hD_Fl : (s.objEntry F).props.get? (.str "lanes") = some (.data (.num fl) true fe fc)
  hD_X : Alt < s.heap.size
  hD_Xk : (s.objEntry Alt).kind.isPlain = true
  hD_Xl : (s.objEntry Alt).props.get? (.str "lanes") = some (.data (.num al) true xe xc)
  hD_lanes : (fl = (F64.fin false 0 (-1074)) ∧ al = (F64.fin false 0 (-1074))) ∨ isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num fl) = false ∨ (fl = (F64.fin false 0 (-1074)) ∧ isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num al) = false)
  hD_Q : Q < s.heap.size
  hD_Qk : (s.objEntry Q).kind.isPlain = true
  hD_Qr : (s.objEntry Q).props.get? (.str "lastRenderedReducer") = some (.data (.obj fB) rw re rc)
  hD_Qs : (s.objEntry Q).props.get? (.str "lastRenderedState") = some (.data (.num cur) sw se sc)
  hD_B : fB < s.heap.size
  hD_Bk : (s.objEntry fB).kind = .func dB
  hD_Bcode : dB.code = BSRGen.basicStateReducer_func
  hD_Bcls : dB.isClassCtor = false
  hD_Bmode : dB.thisMode = .strict
  hD_A : ∀ o, a ≠ .obj o
  hD_GO : bG[JSStr.ofString "objectIs"]? = some bdO
  hD_GOv : bdO.value = some (.obj fO)
  hD_O : fO < s.heap.size
  hD_Ok : (s.objEntry fO).kind = .builtin bdOb
  hD_Otab : eng.builtins[bdOb.id]? = some objectIs
  hD_neq : sameValue a (.num cur) = false
  hD_GH : bG[JSStr.ofString "enqueueConcurrentHookUpdate"]? = some bdH
  hD_GHv : bdH.value = some (.obj fH)
  hD_H : fH < s.heap.size
  hD_Hk : (s.objEntry fH).kind = .func dH
  hD_Hcode : dH.code = ECHUGen.enqueueConcurrentHookUpdate_func
  hD_Hcls : dH.isClassCtor = false
  hD_Hmode : dH.thisMode = .strict
  hD_Henv : dH.env = dD.env
  hD_GEU : bG[JSStr.ofString "enqueueUpdate$1"]? = some bdEU
  hD_GEUv : bdEU.value = some (.obj fEU)
  hD_GGR : bG[JSStr.ofString "getRootForUpdatedFiber"]? = some bdGR
  hD_GGRv : bdGR.value = some (.obj fGR)
  hD_EU : fEU < s.heap.size
  hD_EUk : (s.objEntry fEU).kind = .func dEU
  hD_EUcode : dEU.code = EUGen.fn0_func
  hD_EUcls : dEU.isClassCtor = false
  hD_EUmode : dEU.thisMode = .strict
  hD_EUenv : dEU.env = dD.env
  hD_GA : bG[JSStr.ofString "concurrentQueues"]? = some bdA
  hD_GAv : bdA.value = some (.obj A)
  hD_GQI : bG[JSStr.ofString "concurrentQueuesIndex"]? = some bdQI
  hD_GQIv : bdQI.value = some (.num (F64.fin false 0 (-1074)))
  hD_GQIm : bdQI.mutable = true
  hD_GL : bG[JSStr.ofString "concurrentlyUpdatedLanes"]? = some bdUL
  hD_GLv : bdUL.value = some (.num c)
  hD_GLm : bdUL.mutable = true
  hD_A' : A < s.heap.size
  hD_Ak : (s.objEntry A).kind = .array
  hD_A0 : (s.objEntry A).props.get? (.str "0") = some (.data v0 true e0 c0)
  hD_A1 : (s.objEntry A).props.get? (.str "1") = some (.data v1 true e1 c1)
  hD_A2 : (s.objEntry A).props.get? (.str "2") = some (.data v2 true e2 c2)
  hD_A3 : (s.objEntry A).props.get? (.str "3") = some (.data v3 true e3 c3)
  hD_AL : (s.objEntry A).props.get? (.str "length") = some (.data (.num L) lw le lc)
  hD_L4 : 4 ≤ (Conv.toNat? L).getD 0
  hD_FA : F ≠ A
  hD_XA : Alt ≠ A
  hD_XF : Alt ≠ F
  hD_GRo : fGR < s.heap.size
  hD_GRk : (s.objEntry fGR).kind = .func dGR
  hD_GRcode : dGR.code = GRFGen.getRootForUpdatedFiber_func
  hD_GRcls : dGR.isClassCtor = false
  hD_GRmode : dGR.thisMode = .strict
  hD_GRenv : dGR.env = dD.env
  hD_GRA : fGR ≠ A
  hD_GRF : fGR ≠ F
  hD_GRX : fGR ≠ Alt
  hD_GN : bG[JSStr.ofString "nestedUpdateCount"]? = some bdN
  hD_GNv : bdN.value = some (.num (F64.fin false 0 (-1074)))
  hD_Fr : (s.objEntry F).props.get? (.str "return") = some (.data (.obj Rf) ow oe oc)
  hD_R : Rf < s.heap.size
  hD_Rk : (s.objEntry Rf).kind.isPlain = true
  hD_RA : Rf ≠ A
  hD_RF : Rf ≠ F
  hD_RX : Rf ≠ Alt
  hD_Rr : (s.objEntry Rf).props.get? (.str "return") = some (.data .null rw' re' rc')
  hD_Rt : (s.objEntry Rf).props.get? (.str "tag") = some (.data (.num (F64.fin false 6755399441055744 (-51))) tw te tc)
  hD_Rs : (s.objEntry Rf).props.get? (.str "stateNode") = some (.data (.obj Root) nw ne nc)
  hD_GS : bG[JSStr.ofString "scheduleUpdateOnFiber"]? = some bdSU
  hD_GSv : bdSU.value = some (.obj fS)
  hD_GT : bG[JSStr.ofString "entangleTransitionUpdate"]? = some bdT
  hD_GTv : bdT.value = some (.obj fT)
  hD_So : fS < s.heap.size
  hD_Sk : (s.objEntry fS).kind = .func dS
  hD_To : fT < s.heap.size
  hD_Tk : (s.objEntry fT).kind = .func dT
  hD_SA : fS ≠ A
  hD_SF : fS ≠ F
  hD_SX : fS ≠ Alt
  hD_TA : fT ≠ A
  hD_TF : fT ≠ F
  hD_TX : fT ≠ Alt
  hK_code : dS.code = SUFGen.scheduleUpdateOnFiber_func
  hK_cls : dS.isClassCtor = false
  hK_mode : dS.thisMode = .strict
  hK_GW : bG[JSStr.ofString "workInProgressRoot"]? = some k_bdW
  hK_GWv : k_bdW.value = some .null
  hK_GM : bG[JSStr.ofString "markRootUpdated$1"]? = some k_bdM
  hK_GMv : k_bdM.value = some (.obj k_fM)
  hK_GX : bG[JSStr.ofString "executionContext"]? = some k_bdX
  hK_GXv : k_bdX.value = some (.num k_ec)
  hK_ec : isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num (numberBinOp .bitAnd k_ec (F64.fin false 4503599627370496 (-51)))) = true
  hK_GE : bG[JSStr.ofString "ensureRootIsScheduled"]? = some k_bdE
  hK_GEv : k_bdE.value = some (.obj k_fE)
  hK_Mo : k_fM < s.heap.size
  hK_Mk : (s.objEntry k_fM).kind = .func k_dM
  hK_Mcode : k_dM.code = MRUGen.fn0_func
  hK_Mcls : k_dM.isClassCtor = false
  hK_Mmode : k_dM.thisMode = .strict
  hK_Eo : k_fE < s.heap.size
  hK_Ek : (s.objEntry k_fE).kind = .func k_dE
  hK_ER : k_fE ≠ Root
  hK_MR : k_fM ≠ Root
  hK_p : isStrictlyEqual (.num (F64.fin false 4503599627370496 (-24))) (.num p) = false
  hK_R : Root < s.heap.size
  hK_Rk : (s.objEntry Root).kind.isPlain = true
  hK_Rc : (s.objEntry Root).props.get? (.str "cancelPendingCommit") = some (.data .null k_cw k_ce k_cc)
  hK_Rp : (s.objEntry Root).props.get? (.str "pendingLanes") = some (.data (.num k_pl) true k_pe k_pc)
  hK_Rs : (s.objEntry Root).props.get? (.str "suspendedLanes") = some (.data k_u true k_ue k_uc)
  hK_Ri : (s.objEntry Root).props.get? (.str "pingedLanes") = some (.data k_i true k_ie k_ic)
  hK_Rw : (s.objEntry Root).props.get? (.str "warmLanes") = some (.data k_wv true k_we k_wc)
  hK_Ecode : k_dE.code = ERSGen.ensureRootIsScheduled_func
  hK_Ecls : k_dE.isClassCtor = false
  hK_Emode : k_dE.thisMode = .strict
  hK_Eenv : k_dE.env = dS.env
  hK_GF : bG[JSStr.ofString "firstScheduledRoot"]? = some k_bdF
  hK_GFm : k_bdF.mutable = true
  hK_GFv : k_bdF.value.isSome = true
  hK_GL : bG[JSStr.ofString "lastScheduledRoot"]? = some k_bdL
  hK_GLm : k_bdL.mutable = true
  hK_GLv : k_bdL.value = some .null
  hK_GP : bG[JSStr.ofString "mightHavePendingSyncWork"]? = some k_bdMP
  hK_GPm : k_bdMP.mutable = true
  hK_GPv : k_bdMP.value.isSome = true
  hK_GD : bG[JSStr.ofString "didScheduleMicrotask"]? = some k_bdD
  hK_GDm : k_bdD.mutable = true
  hK_GDv : k_bdD.value = some (.bool false)
  hK_GS : bG[JSStr.ofString "scheduleImmediateRootScheduleTask"]? = some k_bdS
  hK_GSv : k_bdS.value = some (.obj k_fS)
  hK_So : k_fS < s.heap.size
  hK_Sk : (s.objEntry k_fS).kind = .func k_dS
  hK_SR : k_fS ≠ Root
  hK_Rn : (s.objEntry Root).props.get? (.str "next") = some (.data .null k_nw k_ne k_nc)
  hK_Scode : k_dS.code = SIRGen.scheduleImmediateRootScheduleTask_func
  hK_Scls : k_dS.isClassCtor = false
  hK_Smode : k_dS.thisMode = .strict
  hK_Senv : k_dS.env = dS.env
  hK_GQ : bG[JSStr.ofString "scheduleMicrotask"]? = some k_bdQ
  hK_GQv : k_bdQ.value = some (.obj k_fQ)
  hK_Qo : k_fQ < s.heap.size
  hK_Qk : (s.objEntry k_fQ).kind = .builtin k_bQ
  hK_QR : k_fQ ≠ Root
  hK_P : ((s.realms[k_dS.realm]!).intrinsics["%Function.prototype%"]?).isSome = true
  hK_env : dS.env = dD.env
  hX_MA : k_fM ≠ A
  hX_MF : k_fM ≠ F
  hX_MX : k_fM ≠ Alt
  hX_EA : k_fE ≠ A
  hX_EF : k_fE ≠ F
  hX_EX : k_fE ≠ Alt
  hX_SA : k_fS ≠ A
  hX_SF : k_fS ≠ F
  hX_SX : k_fS ≠ Alt
  hX_QA : k_fQ ≠ A
  hX_QF : k_fQ ≠ F
  hX_QX : k_fQ ≠ Alt
  hX_RA : Root ≠ A
  hX_RF : Root ≠ F
  hX_RX : Root ≠ Alt
  hX_TR : fT ≠ Root
  hT_code : dT.code = ETUGen.entangleTransitionUpdate_func
  hT_cls : dT.isClassCtor = false
  hT_mode : dT.thisMode = .strict
  hT_p : isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num (numberBinOp .bitAnd p (F64.fin false 9006649498927104 (-31)))) = true
  hfn : eng.builtins[k_bQ.id]? = some fn
  hqj : QueueJob.QueuesJob fn k_fQ k_bQ

/-- `ClickPre` at the click's start: but the event's priority and transition (and the facts about them), which the
dispatch sets before `setN` runs. -/
structure ClickPre0 (eng : Engine) (fn : BuiltinFn) (fo fL fR fD : ObjId) (d dL dR : FuncData) (s : State) (bG : HashMap JSStr Binding) (oG : Option EnvId) (bdI bdS bdE bdR bdL bdD : Binding) (I S : ObjId) (ec : F64) (dD : FuncData) (F Q : ObjId) (a : Value) (bdRP bdC : Binding) (fI : ObjId) (dI : FuncData) (Alt : ObjId) (aw ae ac : Bool) (fe fc xe xc rw re rc sw se sc : Bool) (fl al : F64) (fB : ObjId) (dB : FuncData) (cur : F64) (bdO : Binding) (fO : ObjId) (bdOb : BuiltinData) (fH fEU fGR fS fT : ObjId) (dH dEU dGR : FuncData) (bdH bdA bdQI bdUL bdN bdEU bdGR bdSU bdT : Binding) (A Rf Root : ObjId) (L c : F64) (lw le lc ow oe oc rw' re' rc' tw te tc nw ne nc : Bool) (v0 v1 v2 v3 : Value) (e0 e1 e2 e3 c0 c1 c2 c3 : Bool) (dS dT : FuncData) (k_bdW k_bdM k_bdX k_bdE : Binding) (k_fM k_fE : ObjId) (k_dM : FuncData) (k_dE : FuncData) (k_pl k_ec : F64) (k_pe k_pc k_ue k_uc k_ie k_ic k_we k_wc k_ce k_cw k_cc : Bool) (k_u k_i k_wv : Value) (k_bdF k_bdL k_bdMP k_bdD k_bdS k_bdQ : Binding) (k_fS k_fQ : ObjId) (k_dS : FuncData) (k_bQ : BuiltinData) (k_ne k_nw k_nc : Bool) : Prop where
  hlt : fo < s.heap.size
  hk : (s.objEntry fo).kind = .func d
  hcode : d.code = DSSGen.dispatchSetState_func
  hcls : d.isClassCtor = false
  hmode : d.thisMode = .strict
  hG : d.env < s.envs.size
  hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG)
  hGL : bG[JSStr.ofString "requestUpdateLane"]? = some bdL
  hGLv : bdL.value = some (.obj fL)
  hGD : bG[JSStr.ofString "dispatchSetStateInternal"]? = some bdD
  hGDv : bdD.value = some (.obj fD)
  hGI : bG[JSStr.ofString "ReactDOMSharedInternals"]? = some bdI
  hGIv : bdI.value = some (.obj I)
  hGS : bG[JSStr.ofString "ReactSharedInternals"]? = some bdS
  hGSv : bdS.value = some (.obj S)
  hGE : bG[JSStr.ofString "executionContext"]? = some bdE
  hGEv : bdE.value = some (.num ec)
  hGR : bG[JSStr.ofString "resolveUpdatePriority"]? = some bdR
  hGRv : bdR.value = some (.obj fR)
  hec : isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num (numberBinOp .bitAnd ec (F64.fin false 4503599627370496 (-51)))) = true
  hL : fL < s.heap.size
  hLk : (s.objEntry fL).kind = .func dL
  hLcode : dL.code = RULGen.requestUpdateLane_func
  hLcls : dL.isClassCtor = false
  hLmode : dL.thisMode = .strict
  hLenv : dL.env = d.env
  hR : fR < s.heap.size
  hRk : (s.objEntry fR).kind = .func dR
  hRcode : dR.code = RULGen.resolveUpdatePriority_func
  hRcls : dR.isClassCtor = false
  hRmode : dR.thisMode = .strict
  hRenv : dR.env = d.env
  hI : I < s.heap.size
  hIk : (s.objEntry I).kind.isPlain = true
  hS : S < s.heap.size
  hSk : (s.objEntry S).kind.isPlain = true
  hD_lt : fD < s.heap.size
  hD_k : (s.objEntry fD).kind = .func dD
  hD_code : dD.code = DSSIGen.dispatchSetStateInternal_func
  hD_cls : dD.isClassCtor = false
  hD_mode : dD.thisMode = .strict
  hD_G : dD.env < s.envs.size
  hD_Ge : Scope.declLike? (s.envEntry dD.env) = some (bG, oG)
  hD_GI : bG[JSStr.ofString "isRenderPhaseUpdate"]? = some bdRP
  hD_GIv : bdRP.value = some (.obj fI)
  hD_I : fI < s.heap.size
  hD_Ik : (s.objEntry fI).kind = .func dI
  hD_Icode : dI.code = IRPUGen.isRenderPhaseUpdate_func
  hD_Icls : dI.isClassCtor = false
  hD_Imode : dI.thisMode = .strict
  hD_Ienv : dI.env = dD.env
  hD_GC : bG[JSStr.ofString "currentlyRenderingFiber"]? = some bdC
  hD_GCv : bdC.value = some .null
  hD_F : F < s.heap.size
  hD_Fk : (s.objEntry F).kind.isPlain = true
  hD_Fa : (s.objEntry F).props.get? (.str "alternate") = some (.data (.obj Alt) aw ae ac)
  hD_Fl : (s.objEntry F).props.get? (.str "lanes") = some (.data (.num fl) true fe fc)
  hD_X : Alt < s.heap.size
  hD_Xk : (s.objEntry Alt).kind.isPlain = true
  hD_Xl : (s.objEntry Alt).props.get? (.str "lanes") = some (.data (.num al) true xe xc)
  hD_lanes : (fl = (F64.fin false 0 (-1074)) ∧ al = (F64.fin false 0 (-1074))) ∨ isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num fl) = false ∨ (fl = (F64.fin false 0 (-1074)) ∧ isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num al) = false)
  hD_Q : Q < s.heap.size
  hD_Qk : (s.objEntry Q).kind.isPlain = true
  hD_Qr : (s.objEntry Q).props.get? (.str "lastRenderedReducer") = some (.data (.obj fB) rw re rc)
  hD_Qs : (s.objEntry Q).props.get? (.str "lastRenderedState") = some (.data (.num cur) sw se sc)
  hD_B : fB < s.heap.size
  hD_Bk : (s.objEntry fB).kind = .func dB
  hD_Bcode : dB.code = BSRGen.basicStateReducer_func
  hD_Bcls : dB.isClassCtor = false
  hD_Bmode : dB.thisMode = .strict
  hD_A : ∀ o, a ≠ .obj o
  hD_GO : bG[JSStr.ofString "objectIs"]? = some bdO
  hD_GOv : bdO.value = some (.obj fO)
  hD_O : fO < s.heap.size
  hD_Ok : (s.objEntry fO).kind = .builtin bdOb
  hD_Otab : eng.builtins[bdOb.id]? = some objectIs
  hD_neq : sameValue a (.num cur) = false
  hD_GH : bG[JSStr.ofString "enqueueConcurrentHookUpdate"]? = some bdH
  hD_GHv : bdH.value = some (.obj fH)
  hD_H : fH < s.heap.size
  hD_Hk : (s.objEntry fH).kind = .func dH
  hD_Hcode : dH.code = ECHUGen.enqueueConcurrentHookUpdate_func
  hD_Hcls : dH.isClassCtor = false
  hD_Hmode : dH.thisMode = .strict
  hD_Henv : dH.env = dD.env
  hD_GEU : bG[JSStr.ofString "enqueueUpdate$1"]? = some bdEU
  hD_GEUv : bdEU.value = some (.obj fEU)
  hD_GGR : bG[JSStr.ofString "getRootForUpdatedFiber"]? = some bdGR
  hD_GGRv : bdGR.value = some (.obj fGR)
  hD_EU : fEU < s.heap.size
  hD_EUk : (s.objEntry fEU).kind = .func dEU
  hD_EUcode : dEU.code = EUGen.fn0_func
  hD_EUcls : dEU.isClassCtor = false
  hD_EUmode : dEU.thisMode = .strict
  hD_EUenv : dEU.env = dD.env
  hD_GA : bG[JSStr.ofString "concurrentQueues"]? = some bdA
  hD_GAv : bdA.value = some (.obj A)
  hD_GQI : bG[JSStr.ofString "concurrentQueuesIndex"]? = some bdQI
  hD_GQIv : bdQI.value = some (.num (F64.fin false 0 (-1074)))
  hD_GQIm : bdQI.mutable = true
  hD_GL : bG[JSStr.ofString "concurrentlyUpdatedLanes"]? = some bdUL
  hD_GLv : bdUL.value = some (.num c)
  hD_GLm : bdUL.mutable = true
  hD_A' : A < s.heap.size
  hD_Ak : (s.objEntry A).kind = .array
  hD_A0 : (s.objEntry A).props.get? (.str "0") = some (.data v0 true e0 c0)
  hD_A1 : (s.objEntry A).props.get? (.str "1") = some (.data v1 true e1 c1)
  hD_A2 : (s.objEntry A).props.get? (.str "2") = some (.data v2 true e2 c2)
  hD_A3 : (s.objEntry A).props.get? (.str "3") = some (.data v3 true e3 c3)
  hD_AL : (s.objEntry A).props.get? (.str "length") = some (.data (.num L) lw le lc)
  hD_L4 : 4 ≤ (Conv.toNat? L).getD 0
  hD_FA : F ≠ A
  hD_XA : Alt ≠ A
  hD_XF : Alt ≠ F
  hD_GRo : fGR < s.heap.size
  hD_GRk : (s.objEntry fGR).kind = .func dGR
  hD_GRcode : dGR.code = GRFGen.getRootForUpdatedFiber_func
  hD_GRcls : dGR.isClassCtor = false
  hD_GRmode : dGR.thisMode = .strict
  hD_GRenv : dGR.env = dD.env
  hD_GRA : fGR ≠ A
  hD_GRF : fGR ≠ F
  hD_GRX : fGR ≠ Alt
  hD_GN : bG[JSStr.ofString "nestedUpdateCount"]? = some bdN
  hD_GNv : bdN.value = some (.num (F64.fin false 0 (-1074)))
  hD_Fr : (s.objEntry F).props.get? (.str "return") = some (.data (.obj Rf) ow oe oc)
  hD_R : Rf < s.heap.size
  hD_Rk : (s.objEntry Rf).kind.isPlain = true
  hD_RA : Rf ≠ A
  hD_RF : Rf ≠ F
  hD_RX : Rf ≠ Alt
  hD_Rr : (s.objEntry Rf).props.get? (.str "return") = some (.data .null rw' re' rc')
  hD_Rt : (s.objEntry Rf).props.get? (.str "tag") = some (.data (.num (F64.fin false 6755399441055744 (-51))) tw te tc)
  hD_Rs : (s.objEntry Rf).props.get? (.str "stateNode") = some (.data (.obj Root) nw ne nc)
  hD_GS : bG[JSStr.ofString "scheduleUpdateOnFiber"]? = some bdSU
  hD_GSv : bdSU.value = some (.obj fS)
  hD_GT : bG[JSStr.ofString "entangleTransitionUpdate"]? = some bdT
  hD_GTv : bdT.value = some (.obj fT)
  hD_So : fS < s.heap.size
  hD_Sk : (s.objEntry fS).kind = .func dS
  hD_To : fT < s.heap.size
  hD_Tk : (s.objEntry fT).kind = .func dT
  hD_SA : fS ≠ A
  hD_SF : fS ≠ F
  hD_SX : fS ≠ Alt
  hD_TA : fT ≠ A
  hD_TF : fT ≠ F
  hD_TX : fT ≠ Alt
  hK_code : dS.code = SUFGen.scheduleUpdateOnFiber_func
  hK_cls : dS.isClassCtor = false
  hK_mode : dS.thisMode = .strict
  hK_GW : bG[JSStr.ofString "workInProgressRoot"]? = some k_bdW
  hK_GWv : k_bdW.value = some .null
  hK_GM : bG[JSStr.ofString "markRootUpdated$1"]? = some k_bdM
  hK_GMv : k_bdM.value = some (.obj k_fM)
  hK_GX : bG[JSStr.ofString "executionContext"]? = some k_bdX
  hK_GXv : k_bdX.value = some (.num k_ec)
  hK_ec : isStrictlyEqual (.num (F64.fin false 0 (-1074))) (.num (numberBinOp .bitAnd k_ec (F64.fin false 4503599627370496 (-51)))) = true
  hK_GE : bG[JSStr.ofString "ensureRootIsScheduled"]? = some k_bdE
  hK_GEv : k_bdE.value = some (.obj k_fE)
  hK_Mo : k_fM < s.heap.size
  hK_Mk : (s.objEntry k_fM).kind = .func k_dM
  hK_Mcode : k_dM.code = MRUGen.fn0_func
  hK_Mcls : k_dM.isClassCtor = false
  hK_Mmode : k_dM.thisMode = .strict
  hK_Eo : k_fE < s.heap.size
  hK_Ek : (s.objEntry k_fE).kind = .func k_dE
  hK_ER : k_fE ≠ Root
  hK_MR : k_fM ≠ Root
  hK_R : Root < s.heap.size
  hK_Rk : (s.objEntry Root).kind.isPlain = true
  hK_Rc : (s.objEntry Root).props.get? (.str "cancelPendingCommit") = some (.data .null k_cw k_ce k_cc)
  hK_Rp : (s.objEntry Root).props.get? (.str "pendingLanes") = some (.data (.num k_pl) true k_pe k_pc)
  hK_Rs : (s.objEntry Root).props.get? (.str "suspendedLanes") = some (.data k_u true k_ue k_uc)
  hK_Ri : (s.objEntry Root).props.get? (.str "pingedLanes") = some (.data k_i true k_ie k_ic)
  hK_Rw : (s.objEntry Root).props.get? (.str "warmLanes") = some (.data k_wv true k_we k_wc)
  hK_Ecode : k_dE.code = ERSGen.ensureRootIsScheduled_func
  hK_Ecls : k_dE.isClassCtor = false
  hK_Emode : k_dE.thisMode = .strict
  hK_Eenv : k_dE.env = dS.env
  hK_GF : bG[JSStr.ofString "firstScheduledRoot"]? = some k_bdF
  hK_GFm : k_bdF.mutable = true
  hK_GFv : k_bdF.value.isSome = true
  hK_GL : bG[JSStr.ofString "lastScheduledRoot"]? = some k_bdL
  hK_GLm : k_bdL.mutable = true
  hK_GLv : k_bdL.value = some .null
  hK_GP : bG[JSStr.ofString "mightHavePendingSyncWork"]? = some k_bdMP
  hK_GPm : k_bdMP.mutable = true
  hK_GPv : k_bdMP.value.isSome = true
  hK_GD : bG[JSStr.ofString "didScheduleMicrotask"]? = some k_bdD
  hK_GDm : k_bdD.mutable = true
  hK_GDv : k_bdD.value = some (.bool false)
  hK_GS : bG[JSStr.ofString "scheduleImmediateRootScheduleTask"]? = some k_bdS
  hK_GSv : k_bdS.value = some (.obj k_fS)
  hK_So : k_fS < s.heap.size
  hK_Sk : (s.objEntry k_fS).kind = .func k_dS
  hK_SR : k_fS ≠ Root
  hK_Rn : (s.objEntry Root).props.get? (.str "next") = some (.data .null k_nw k_ne k_nc)
  hK_Scode : k_dS.code = SIRGen.scheduleImmediateRootScheduleTask_func
  hK_Scls : k_dS.isClassCtor = false
  hK_Smode : k_dS.thisMode = .strict
  hK_Senv : k_dS.env = dS.env
  hK_GQ : bG[JSStr.ofString "scheduleMicrotask"]? = some k_bdQ
  hK_GQv : k_bdQ.value = some (.obj k_fQ)
  hK_Qo : k_fQ < s.heap.size
  hK_Qk : (s.objEntry k_fQ).kind = .builtin k_bQ
  hK_QR : k_fQ ≠ Root
  hK_P : ((s.realms[k_dS.realm]!).intrinsics["%Function.prototype%"]?).isSome = true
  hK_env : dS.env = dD.env
  hX_MA : k_fM ≠ A
  hX_MF : k_fM ≠ F
  hX_MX : k_fM ≠ Alt
  hX_EA : k_fE ≠ A
  hX_EF : k_fE ≠ F
  hX_EX : k_fE ≠ Alt
  hX_SA : k_fS ≠ A
  hX_SF : k_fS ≠ F
  hX_SX : k_fS ≠ Alt
  hX_QA : k_fQ ≠ A
  hX_QF : k_fQ ≠ F
  hX_QX : k_fQ ≠ Alt
  hX_RA : Root ≠ A
  hX_RF : Root ≠ F
  hX_RX : Root ≠ Alt
  hX_TR : fT ≠ Root
  hT_code : dT.code = ETUGen.entangleTransitionUpdate_func
  hT_cls : dT.isClassCtor = false
  hT_mode : dT.thisMode = .strict
  hfn : eng.builtins[k_bQ.id]? = some fn
  hqj : QueueJob.QueuesJob fn k_fQ k_bQ

theorem cfalse {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α} (h : x ∉ l) : l.contains x = false := by
  cases hc : l.contains x
  · rfl
  · exact absurd (List.contains_iff_mem.mp hc) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **Through a frame** that writes none of the bindings and properties `setN` reads, but the event's priority and
transition (their new values `p'`, null at the end). -/
theorem ClickPre0.frame {eng : Engine} {fn : BuiltinFn} {fo fL fR fD : ObjId} {d dL dR : FuncData} {s : State} {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdI bdS bdE bdR bdL bdD : Binding} {I S : ObjId} {ec : F64} {dD : FuncData} {F Q : ObjId} {a : Value} {bdRP bdC : Binding} {fI : ObjId} {dI : FuncData} {Alt : ObjId} {aw ae ac : Bool} {fe fc xe xc rw re rc sw se sc : Bool} {fl al : F64} {fB : ObjId} {dB : FuncData} {cur : F64} {bdO : Binding} {fO : ObjId} {bdOb : BuiltinData} {fH fEU fGR fS fT : ObjId} {dH dEU dGR : FuncData} {bdH bdA bdQI bdUL bdN bdEU bdGR bdSU bdT : Binding} {A Rf Root : ObjId} {L c : F64} {lw le lc ow oe oc rw' re' rc' tw te tc nw ne nc : Bool} {v0 v1 v2 v3 : Value} {e0 e1 e2 e3 c0 c1 c2 c3 : Bool} {dS dT : FuncData} {k_bdW k_bdM k_bdX k_bdE : Binding} {k_fM k_fE : ObjId} {k_dM : FuncData} {k_dE : FuncData} {k_pl k_ec : F64} {k_pe k_pc k_ue k_uc k_ie k_ic k_we k_wc k_ce k_cw k_cc : Bool} {k_u k_i k_wv : Value} {k_bdF k_bdL k_bdMP k_bdD k_bdS k_bdQ : Binding} {k_fS k_fQ : ObjId} {k_dS : FuncData} {k_bQ : BuiltinData} {k_ne k_nw k_nc : Bool} {w : State} {fp : Footprint}
    (hC : ClickPre0 eng fn fo fL fR fD d dL dR s bG oG bdI bdS bdE bdR bdL bdD I S ec dD F Q a bdRP bdC fI dI Alt aw ae ac fe fc xe xc rw re rc sw se sc fl al fB dB cur bdO fO bdOb fH fEU fGR fS fT dH dEU dGR bdH bdA bdQI bdUL bdN bdEU bdGR bdSU bdT A Rf Root L c lw le lc ow oe oc rw' re' rc' tw te tc nw ne nc v0 v1 v2 v3 e0 e1 e2 e3 c0 c1 c2 c3 dS dT k_bdW k_bdM k_bdX k_bdE k_fM k_fE k_dM k_dE k_pl k_ec k_pe k_pc k_ue k_uc k_ie k_ic k_we k_wc k_ce k_cw k_cc k_u k_i k_wv k_bdF k_bdL k_bdMP k_bdD k_bdS k_bdQ k_fS k_fQ k_dS k_bQ k_ne k_nw k_nc) (hF : Frame fp s w) (hsame : dD.env = d.env)
    (hb : ∀ q ∈ fp.binds, q.2 ∉ [JSStr.ofString "ReactDOMSharedInternals", JSStr.ofString "ReactSharedInternals", JSStr.ofString "concurrentQueues", JSStr.ofString "concurrentQueuesIndex", JSStr.ofString "concurrentlyUpdatedLanes", JSStr.ofString "currentlyRenderingFiber", JSStr.ofString "didScheduleMicrotask", JSStr.ofString "dispatchSetStateInternal", JSStr.ofString "enqueueConcurrentHookUpdate", JSStr.ofString "enqueueUpdate$1", JSStr.ofString "ensureRootIsScheduled", JSStr.ofString "entangleTransitionUpdate", JSStr.ofString "executionContext", JSStr.ofString "firstScheduledRoot", JSStr.ofString "getRootForUpdatedFiber", JSStr.ofString "isRenderPhaseUpdate", JSStr.ofString "lastScheduledRoot", JSStr.ofString "markRootUpdated$1", JSStr.ofString "mightHavePendingSyncWork", JSStr.ofString "nestedUpdateCount", JSStr.ofString "objectIs", JSStr.ofString "requestUpdateLane", JSStr.ofString "resolveUpdatePriority", JSStr.ofString "scheduleImmediateRootScheduleTask", JSStr.ofString "scheduleMicrotask", JSStr.ofString "scheduleUpdateOnFiber", JSStr.ofString "workInProgressRoot"])
    (hp : ∀ q ∈ fp.props, q ∉ [(F, PropKey.str (JSStr.ofString "alternate")), (F, PropKey.str (JSStr.ofString "lanes")), (Alt, PropKey.str (JSStr.ofString "lanes")), (Q, PropKey.str (JSStr.ofString "lastRenderedReducer")), (Q, PropKey.str (JSStr.ofString "lastRenderedState")), (A, PropKey.str (JSStr.ofString "0")), (A, PropKey.str (JSStr.ofString "1")), (A, PropKey.str (JSStr.ofString "2")), (A, PropKey.str (JSStr.ofString "3")), (A, PropKey.str (JSStr.ofString "length")), (F, PropKey.str (JSStr.ofString "return")), (Rf, PropKey.str (JSStr.ofString "return")), (Rf, PropKey.str (JSStr.ofString "tag")), (Rf, PropKey.str (JSStr.ofString "stateNode")), (Root, PropKey.str (JSStr.ofString "cancelPendingCommit")), (Root, PropKey.str (JSStr.ofString "pendingLanes")), (Root, PropKey.str (JSStr.ofString "suspendedLanes")), (Root, PropKey.str (JSStr.ofString "pingedLanes")), (Root, PropKey.str (JSStr.ofString "warmLanes")), (Root, PropKey.str (JSStr.ofString "next"))])
    (hIp' : PropIs w I (JSStr.ofString "p") (.num (F64.fin false 4503599627370496 (-51))))
    (hST' : PropIs w S (JSStr.ofString "T") .null) :
    ∃ (bG' : HashMap JSStr Binding) (wp' ep' cp' wt' et' ct' : Bool), ClickPre eng fn fo fL fR fD d dL dR w bG' oG bdI bdS bdE bdR bdL bdD I S (F64.fin false 4503599627370496 (-51)) ec wp' ep' cp' wt' et' ct' dD F Q a bdRP bdC fI dI Alt aw ae ac fe fc xe xc rw re rc sw se sc fl al fB dB cur bdO fO bdOb fH fEU fGR fS fT dH dEU dGR bdH bdA bdQI bdUL bdN bdEU bdGR bdSU bdT A Rf Root L c lw le lc ow oe oc rw' re' rc' tw te tc nw ne nc v0 v1 v2 v3 e0 e1 e2 e3 c0 c1 c2 c3 dS dT k_bdW k_bdM k_bdX k_bdE k_fM k_fE k_dM k_dE k_pl k_ec k_pe k_pc k_ue k_uc k_ie k_ic k_we k_wc k_ce k_cw k_cc k_u k_i k_wv k_bdF k_bdL k_bdMP k_bdD k_bdS k_bdQ k_fS k_fQ k_dS k_bQ k_ne k_nw k_nc := by
  obtain ⟨bG', hd, hag⟩ := declLike_frame hF hC.hG hC.hGe
  obtain ⟨ep', cp', hIp2⟩ := hIp'
  obtain ⟨et', ct', hST2⟩ := hST'
  refine ⟨bG', true, ep', cp', true, et', ct', ?_⟩
  exact {
    hlt := Nat.lt_of_lt_of_le hC.hlt hF.heap_le
    hk := by rw [kind_frame hF hC.hlt]; exact hC.hk
    hcode := hC.hcode
    hcls := hC.hcls
    hmode := hC.hmode
    hG := Nat.lt_of_lt_of_le hC.hG hF.envs_le
    hGe := hd
    hGL := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hGL
    hGLv := hC.hGLv
    hGD := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hGD
    hGDv := hC.hGDv
    hGI := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hGI
    hGIv := hC.hGIv
    hGS := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hGS
    hGSv := hC.hGSv
    hGE := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hGE
    hGEv := hC.hGEv
    hGR := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hGR
    hGRv := hC.hGRv
    hec := hC.hec
    hL := Nat.lt_of_lt_of_le hC.hL hF.heap_le
    hLk := by rw [kind_frame hF hC.hL]; exact hC.hLk
    hLcode := hC.hLcode
    hLcls := hC.hLcls
    hLmode := hC.hLmode
    hLenv := hC.hLenv
    hR := Nat.lt_of_lt_of_le hC.hR hF.heap_le
    hRk := by rw [kind_frame hF hC.hR]; exact hC.hRk
    hRcode := hC.hRcode
    hRcls := hC.hRcls
    hRmode := hC.hRmode
    hRenv := hC.hRenv
    hI := Nat.lt_of_lt_of_le hC.hI hF.heap_le
    hIk := by rw [kind_frame hF hC.hI]; exact hC.hIk
    hIp := hIp2
    hp := by first | rfl | decide | simp only [js_simp]
    hS := Nat.lt_of_lt_of_le hC.hS hF.heap_le
    hSk := by rw [kind_frame hF hC.hS]; exact hC.hSk
    hST := hST2
    hD_lt := Nat.lt_of_lt_of_le hC.hD_lt hF.heap_le
    hD_k := by rw [kind_frame hF hC.hD_lt]; exact hC.hD_k
    hD_code := hC.hD_code
    hD_cls := hC.hD_cls
    hD_mode := hC.hD_mode
    hD_G := Nat.lt_of_lt_of_le hC.hD_G hF.envs_le
    hD_Ge := by rw [hsame]; exact hd
    hD_GI := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GI
    hD_GIv := hC.hD_GIv
    hD_I := Nat.lt_of_lt_of_le hC.hD_I hF.heap_le
    hD_Ik := by rw [kind_frame hF hC.hD_I]; exact hC.hD_Ik
    hD_Icode := hC.hD_Icode
    hD_Icls := hC.hD_Icls
    hD_Imode := hC.hD_Imode
    hD_Ienv := hC.hD_Ienv
    hD_GC := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GC
    hD_GCv := hC.hD_GCv
    hD_F := Nat.lt_of_lt_of_le hC.hD_F hF.heap_le
    hD_Fk := by rw [kind_frame hF hC.hD_F]; exact hC.hD_Fk
    hD_Fa := by rw [props_frame hF hC.hD_F (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Fa
    hD_Fl := by rw [props_frame hF hC.hD_F (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Fl
    hD_X := Nat.lt_of_lt_of_le hC.hD_X hF.heap_le
    hD_Xk := by rw [kind_frame hF hC.hD_X]; exact hC.hD_Xk
    hD_Xl := by rw [props_frame hF hC.hD_X (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Xl
    hD_lanes := hC.hD_lanes
    hD_Q := Nat.lt_of_lt_of_le hC.hD_Q hF.heap_le
    hD_Qk := by rw [kind_frame hF hC.hD_Q]; exact hC.hD_Qk
    hD_Qr := by rw [props_frame hF hC.hD_Q (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Qr
    hD_Qs := by rw [props_frame hF hC.hD_Q (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Qs
    hD_B := Nat.lt_of_lt_of_le hC.hD_B hF.heap_le
    hD_Bk := by rw [kind_frame hF hC.hD_B]; exact hC.hD_Bk
    hD_Bcode := hC.hD_Bcode
    hD_Bcls := hC.hD_Bcls
    hD_Bmode := hC.hD_Bmode
    hD_A := hC.hD_A
    hD_GO := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GO
    hD_GOv := hC.hD_GOv
    hD_O := Nat.lt_of_lt_of_le hC.hD_O hF.heap_le
    hD_Ok := by rw [kind_frame hF hC.hD_O]; exact hC.hD_Ok
    hD_Otab := hC.hD_Otab
    hD_neq := hC.hD_neq
    hD_GH := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GH
    hD_GHv := hC.hD_GHv
    hD_H := Nat.lt_of_lt_of_le hC.hD_H hF.heap_le
    hD_Hk := by rw [kind_frame hF hC.hD_H]; exact hC.hD_Hk
    hD_Hcode := hC.hD_Hcode
    hD_Hcls := hC.hD_Hcls
    hD_Hmode := hC.hD_Hmode
    hD_Henv := hC.hD_Henv
    hD_GEU := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GEU
    hD_GEUv := hC.hD_GEUv
    hD_GGR := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GGR
    hD_GGRv := hC.hD_GGRv
    hD_EU := Nat.lt_of_lt_of_le hC.hD_EU hF.heap_le
    hD_EUk := by rw [kind_frame hF hC.hD_EU]; exact hC.hD_EUk
    hD_EUcode := hC.hD_EUcode
    hD_EUcls := hC.hD_EUcls
    hD_EUmode := hC.hD_EUmode
    hD_EUenv := hC.hD_EUenv
    hD_GA := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GA
    hD_GAv := hC.hD_GAv
    hD_GQI := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GQI
    hD_GQIv := hC.hD_GQIv
    hD_GQIm := hC.hD_GQIm
    hD_GL := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GL
    hD_GLv := hC.hD_GLv
    hD_GLm := hC.hD_GLm
    hD_A' := Nat.lt_of_lt_of_le hC.hD_A' hF.heap_le
    hD_Ak := by rw [kind_frame hF hC.hD_A']; exact hC.hD_Ak
    hD_A0 := by rw [props_frame hF hC.hD_A' (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_A0
    hD_A1 := by rw [props_frame hF hC.hD_A' (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_A1
    hD_A2 := by rw [props_frame hF hC.hD_A' (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_A2
    hD_A3 := by rw [props_frame hF hC.hD_A' (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_A3
    hD_AL := by rw [props_frame hF hC.hD_A' (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_AL
    hD_L4 := hC.hD_L4
    hD_FA := hC.hD_FA
    hD_XA := hC.hD_XA
    hD_XF := hC.hD_XF
    hD_GRo := Nat.lt_of_lt_of_le hC.hD_GRo hF.heap_le
    hD_GRk := by rw [kind_frame hF hC.hD_GRo]; exact hC.hD_GRk
    hD_GRcode := hC.hD_GRcode
    hD_GRcls := hC.hD_GRcls
    hD_GRmode := hC.hD_GRmode
    hD_GRenv := hC.hD_GRenv
    hD_GRA := hC.hD_GRA
    hD_GRF := hC.hD_GRF
    hD_GRX := hC.hD_GRX
    hD_GN := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GN
    hD_GNv := hC.hD_GNv
    hD_Fr := by rw [props_frame hF hC.hD_F (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Fr
    hD_R := Nat.lt_of_lt_of_le hC.hD_R hF.heap_le
    hD_Rk := by rw [kind_frame hF hC.hD_R]; exact hC.hD_Rk
    hD_RA := hC.hD_RA
    hD_RF := hC.hD_RF
    hD_RX := hC.hD_RX
    hD_Rr := by rw [props_frame hF hC.hD_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Rr
    hD_Rt := by rw [props_frame hF hC.hD_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Rt
    hD_Rs := by rw [props_frame hF hC.hD_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hD_Rs
    hD_GS := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GS
    hD_GSv := hC.hD_GSv
    hD_GT := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hD_GT
    hD_GTv := hC.hD_GTv
    hD_So := Nat.lt_of_lt_of_le hC.hD_So hF.heap_le
    hD_Sk := by rw [kind_frame hF hC.hD_So]; exact hC.hD_Sk
    hD_To := Nat.lt_of_lt_of_le hC.hD_To hF.heap_le
    hD_Tk := by rw [kind_frame hF hC.hD_To]; exact hC.hD_Tk
    hD_SA := hC.hD_SA
    hD_SF := hC.hD_SF
    hD_SX := hC.hD_SX
    hD_TA := hC.hD_TA
    hD_TF := hC.hD_TF
    hD_TX := hC.hD_TX
    hK_code := hC.hK_code
    hK_cls := hC.hK_cls
    hK_mode := hC.hK_mode
    hK_GW := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GW
    hK_GWv := hC.hK_GWv
    hK_GM := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GM
    hK_GMv := hC.hK_GMv
    hK_GX := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GX
    hK_GXv := hC.hK_GXv
    hK_ec := hC.hK_ec
    hK_GE := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GE
    hK_GEv := hC.hK_GEv
    hK_Mo := Nat.lt_of_lt_of_le hC.hK_Mo hF.heap_le
    hK_Mk := by rw [kind_frame hF hC.hK_Mo]; exact hC.hK_Mk
    hK_Mcode := hC.hK_Mcode
    hK_Mcls := hC.hK_Mcls
    hK_Mmode := hC.hK_Mmode
    hK_Eo := Nat.lt_of_lt_of_le hC.hK_Eo hF.heap_le
    hK_Ek := by rw [kind_frame hF hC.hK_Eo]; exact hC.hK_Ek
    hK_ER := hC.hK_ER
    hK_MR := hC.hK_MR
    hK_p := by first | rfl | decide | simp only [js_simp]
    hK_R := Nat.lt_of_lt_of_le hC.hK_R hF.heap_le
    hK_Rk := by rw [kind_frame hF hC.hK_R]; exact hC.hK_Rk
    hK_Rc := by rw [props_frame hF hC.hK_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hK_Rc
    hK_Rp := by rw [props_frame hF hC.hK_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hK_Rp
    hK_Rs := by rw [props_frame hF hC.hK_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hK_Rs
    hK_Ri := by rw [props_frame hF hC.hK_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hK_Ri
    hK_Rw := by rw [props_frame hF hC.hK_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hK_Rw
    hK_Ecode := hC.hK_Ecode
    hK_Ecls := hC.hK_Ecls
    hK_Emode := hC.hK_Emode
    hK_Eenv := hC.hK_Eenv
    hK_GF := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GF
    hK_GFm := hC.hK_GFm
    hK_GFv := hC.hK_GFv
    hK_GL := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GL
    hK_GLm := hC.hK_GLm
    hK_GLv := hC.hK_GLv
    hK_GP := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GP
    hK_GPm := hC.hK_GPm
    hK_GPv := hC.hK_GPv
    hK_GD := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GD
    hK_GDm := hC.hK_GDm
    hK_GDv := hC.hK_GDv
    hK_GS := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GS
    hK_GSv := hC.hK_GSv
    hK_So := Nat.lt_of_lt_of_le hC.hK_So hF.heap_le
    hK_Sk := by rw [kind_frame hF hC.hK_So]; exact hC.hK_Sk
    hK_SR := hC.hK_SR
    hK_Rn := by rw [props_frame hF hC.hK_R (cfalse fun hm => hp _ hm (by simp))]; exact hC.hK_Rn
    hK_Scode := hC.hK_Scode
    hK_Scls := hC.hK_Scls
    hK_Smode := hC.hK_Smode
    hK_Senv := hC.hK_Senv
    hK_GQ := by rw [hag _ (fun hm => hb _ hm (by simp))]; exact hC.hK_GQ
    hK_GQv := hC.hK_GQv
    hK_Qo := Nat.lt_of_lt_of_le hC.hK_Qo hF.heap_le
    hK_Qk := by rw [kind_frame hF hC.hK_Qo]; exact hC.hK_Qk
    hK_QR := hC.hK_QR
    hK_P := by rw [hF.realms_eq]; exact hC.hK_P
    hK_env := hC.hK_env
    hX_MA := hC.hX_MA
    hX_MF := hC.hX_MF
    hX_MX := hC.hX_MX
    hX_EA := hC.hX_EA
    hX_EF := hC.hX_EF
    hX_EX := hC.hX_EX
    hX_SA := hC.hX_SA
    hX_SF := hC.hX_SF
    hX_SX := hC.hX_SX
    hX_QA := hC.hX_QA
    hX_QF := hC.hX_QF
    hX_QX := hC.hX_QX
    hX_RA := hC.hX_RA
    hX_RF := hC.hX_RF
    hX_RX := hC.hX_RX
    hX_TR := hC.hX_TR
    hT_code := hC.hT_code
    hT_cls := hC.hT_cls
    hT_mode := hC.hT_mode
    hT_p := by first | rfl | decide | simp only [js_simp]
    hfn := hC.hfn
    hqj := hC.hqj
  }

section
variable {σ : Type} {answer : HostAnswer σ}

/-- The writes a dispatched click makes before its handler: what `setN` reads is none of them. -/
theorem names_avoid : ∀ x ∈ [JSStr.ofString "return_targetInst", JSStr.ofString "isInsideEventHandler",
    JSStr.ofString "lastMouseEvent", JSStr.ofString "lastMovementX", JSStr.ofString "lastMovementY"],
    x ∉ [JSStr.ofString "ReactDOMSharedInternals", JSStr.ofString "ReactSharedInternals", JSStr.ofString "concurrentQueues", JSStr.ofString "concurrentQueuesIndex", JSStr.ofString "concurrentlyUpdatedLanes", JSStr.ofString "currentlyRenderingFiber", JSStr.ofString "didScheduleMicrotask", JSStr.ofString "dispatchSetStateInternal", JSStr.ofString "enqueueConcurrentHookUpdate", JSStr.ofString "enqueueUpdate$1", JSStr.ofString "ensureRootIsScheduled", JSStr.ofString "entangleTransitionUpdate", JSStr.ofString "executionContext", JSStr.ofString "firstScheduledRoot", JSStr.ofString "getRootForUpdatedFiber", JSStr.ofString "isRenderPhaseUpdate", JSStr.ofString "lastScheduledRoot", JSStr.ofString "markRootUpdated$1", JSStr.ofString "mightHavePendingSyncWork", JSStr.ofString "nestedUpdateCount", JSStr.ofString "objectIs", JSStr.ofString "requestUpdateLane", JSStr.ofString "resolveUpdatePriority", JSStr.ofString "scheduleImmediateRootScheduleTask", JSStr.ofString "scheduleMicrotask", JSStr.ofString "scheduleUpdateOnFiber", JSStr.ofString "workInProgressRoot"] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **The counter's handler, for a dispatched click** (`ReactClickFire.fire_obligation`'s `hH`): from any state the
dispatcher's steps and React's dispatch reach (the event's transition null, its priority discrete, the handler flag
set), calling the `onClick` arrow `H` runs `setN(n + 1)` (`ReactOnClick.onClick_spec`, `ReactClick.click_builtin`
from `setN`'s premises at the click's start, `ClickPre`, carried there): one job queued, the root scheduled, written
only `fpClick`. -/
theorem handler_spec {eng : Engine} {T : ObjId → Prop} {fn : BuiltinFn} {fo fL fR fD : ObjId} {d dL dR : FuncData} {s0 : State} {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdI bdS bdE bdR bdL bdD : Binding} {I S : ObjId} {ec : F64} {dD : FuncData} {F Q : ObjId} {a : Value} {bdRP bdC : Binding} {fI : ObjId} {dI : FuncData} {Alt : ObjId} {aw ae ac : Bool} {fe fc xe xc rw re rc sw se sc : Bool} {fl al : F64} {fB : ObjId} {dB : FuncData} {cur : F64} {bdO : Binding} {fO : ObjId} {bdOb : BuiltinData} {fH fEU fGR fS fT : ObjId} {dH dEU dGR : FuncData} {bdH bdA bdQI bdUL bdN bdEU bdGR bdSU bdT : Binding} {A Rf Root : ObjId} {L c : F64} {lw le lc ow oe oc rw' re' rc' tw te tc nw ne nc : Bool} {v0 v1 v2 v3 : Value} {e0 e1 e2 e3 c0 c1 c2 c3 : Bool} {dS dT : FuncData} {k_bdW k_bdM k_bdX k_bdE : Binding} {k_fM k_fE : ObjId} {k_dM : FuncData} {k_dE : FuncData} {k_pl k_ec : F64} {k_pe k_pc k_ue k_uc k_ie k_ic k_we k_wc k_ce k_cw k_cc : Bool} {k_u k_i k_wv : Value} {k_bdF k_bdL k_bdMP k_bdD k_bdS k_bdQ : Binding} {k_fS k_fQ : ObjId} {k_dS : FuncData} {k_bQ : BuiltinData} {k_ne k_nw k_nc : Bool}
    {H SF : ObjId} {dOC : FuncData} {bK : HashMap JSStr Binding} {oK : Option EnvId} {bdn bds : Binding} {v : F64}
    (hC : ClickPre0 eng fn fo fL fR fD d dL dR s0 bG oG bdI bdS bdE bdR bdL bdD I S ec dD F Q a bdRP bdC fI dI Alt aw ae ac fe fc xe xc rw re rc sw se sc fl al fB dB cur bdO fO bdOb fH fEU fGR fS fT dH dEU dGR bdH bdA bdQI bdUL bdN bdEU bdGR bdSU bdT A Rf Root L c lw le lc ow oe oc rw' re' rc' tw te tc nw ne nc v0 v1 v2 v3 e0 e1 e2 e3 c0 c1 c2 c3 dS dT k_bdW k_bdM k_bdX k_bdE k_fM k_fE k_dM k_dE k_pl k_ec k_pe k_pc k_ue k_uc k_ie k_ic k_we k_wc k_ce k_cw k_cc k_u k_i k_wv k_bdF k_bdL k_bdMP k_bdD k_bdS k_bdQ k_fS k_fQ k_dS k_bQ k_ne k_nw k_nc) (hsame : dD.env = d.env)
    (hHo : H < s0.heap.size) (hHk : (s0.objEntry H).kind = .func dOC) (hHcode : dOC.code = ReactCounter.onClickFunc)
    (hHcls : dOC.isClassCtor = false) (hHmode : dOC.thisMode = .lexical)
    (hHG : dOC.env < s0.envs.size) (hHGe : Scope.declLike? (s0.envEntry dOC.env) = some (bK, oK)) (hHne : dOC.env ≠ d.env)
    (hGn : bK[JSStr.ofString "n"]? = some bdn) (hGnv : bdn.value = some (.num v))
    (hGs : bK[JSStr.ofString "setN"]? = some bds) (hGsv : bds.value = some (.obj SF))
    (hSF : SF < s0.heap.size) (hSFk : (s0.objEntry SF).kind = .bound fo .null #[.obj F, .obj Q])
    (ha : a = .num (numberBinOp .add v (F64.fin false 4503599627370496 (-52))))
    (hnT : ∀ o ∈ [A, Alt, F, Q, Rf, Root], ¬ T o) :
    ∀ wB w3 h3 (E' : Value), (∃ fpX, ReactClickFire.Within T (ReactClickFire.capFp d.env S I) fpX ∧ Frame fpX s0 wB) →
      Frame ((ReactDispatchDiscrete.FPD S I).union ((ReactDispatchEvent.fpB d.env).union
        (ReactDispatchClick.fpPlug d.env))) wB w3 →
      PropIs w3 S (JSStr.ofString "T") .null →
      PropIs w3 I (JSStr.ofString "p") (.num (F64.fin false 4503599627370496 (-51))) →
      BindIs w3 d.env (JSStr.ofString "isInsideEventHandler") (.bool true) → 400 ≤ w3.fuel →
      WP eng answer (ES.callDepth - 8) h3 (callImpl eng (.obj H) .undefined #[E']) w3 fun r w' _ =>
        Frame (ReactClick.fpClick dD.env A F Alt Root) w3 w' ∧ r = .undefined ∧
        ∃ wD, ReactClick.Done wD w' dD.env oG Root (numberBinOp .bitOr k_pl (F64.fin false 4503599627370496 (-51))) k_pe k_pc
          (ReactClick.fpClick dD.env A F Alt Root) := by
  intro wB w3 h3 E' ⟨fpX, hW, hFX⟩ hFb hT hp hI hk
  have hFall := frame_trans hFX hFb
  have hbA : ∀ q ∈ (fpX.union ((ReactDispatchDiscrete.FPD S I).union ((ReactDispatchEvent.fpB d.env).union
      (ReactDispatchClick.fpPlug d.env)))).binds, q.1 = d.env ∧ q.2 ∈ [JSStr.ofString "return_targetInst",
      JSStr.ofString "isInsideEventHandler", JSStr.ofString "lastMouseEvent", JSStr.ofString "lastMovementX",
      JSStr.ofString "lastMovementY"] := by
    intro q hq
    simp only [Footprint.union, List.mem_append] at hq
    rcases hq with h | h
    · have h' := hW.1 q h
      simp [ReactClickFire.capFp, Footprint.union, ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB,
        ReactBatched.fpI] at h'
      rcases h' with rfl | rfl <;> simp
    · simp [ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB, ReactDispatchClick.fpPlug, Footprint.union,
        ReactBatched.fpI, ReactClickContract.fpMouse] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  have hpA : ∀ q ∈ (fpX.union ((ReactDispatchDiscrete.FPD S I).union ((ReactDispatchEvent.fpB d.env).union
      (ReactDispatchClick.fpPlug d.env)))).props, T q.1 ∨ q = (S, PropKey.str (JSStr.ofString "T")) ∨
      q = (I, PropKey.str (JSStr.ofString "p")) := by
    intro q hq
    simp only [Footprint.union, List.mem_append] at hq
    rcases hq with h | h
    · rcases hW.2.1 q h with h' | h'
      · exact Or.inl h'
      · simp [ReactClickFire.capFp, Footprint.union, ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB,
          ReactBatched.fpI] at h'
        exact Or.inr h'
    · simp [ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB, ReactDispatchClick.fpPlug, Footprint.union,
        ReactBatched.fpI, ReactClickContract.fpMouse] at h
      exact Or.inr h
  have hnotp : ∀ q : ObjId × PropKey, ¬ T q.1 → q.2 = PropKey.str (JSStr.ofString "T") ∨
      q.2 = PropKey.str (JSStr.ofString "p") ∨ q.1 ∉ [A, Alt, F, Q, Rf, Root] → True := fun _ _ _ => trivial
  have hpp : ∀ q ∈ ((fpX.union ((ReactDispatchDiscrete.FPD S I).union ((ReactDispatchEvent.fpB d.env).union
      (ReactDispatchClick.fpPlug d.env)))).union {}).props, q ∉ [(F, PropKey.str (JSStr.ofString "alternate")), (F, PropKey.str (JSStr.ofString "lanes")), (Alt, PropKey.str (JSStr.ofString "lanes")), (Q, PropKey.str (JSStr.ofString "lastRenderedReducer")), (Q, PropKey.str (JSStr.ofString "lastRenderedState")), (A, PropKey.str (JSStr.ofString "0")), (A, PropKey.str (JSStr.ofString "1")), (A, PropKey.str (JSStr.ofString "2")), (A, PropKey.str (JSStr.ofString "3")), (A, PropKey.str (JSStr.ofString "length")), (F, PropKey.str (JSStr.ofString "return")), (Rf, PropKey.str (JSStr.ofString "return")), (Rf, PropKey.str (JSStr.ofString "tag")), (Rf, PropKey.str (JSStr.ofString "stateNode")), (Root, PropKey.str (JSStr.ofString "cancelPendingCommit")), (Root, PropKey.str (JSStr.ofString "pendingLanes")), (Root, PropKey.str (JSStr.ofString "suspendedLanes")), (Root, PropKey.str (JSStr.ofString "pingedLanes")), (Root, PropKey.str (JSStr.ofString "warmLanes")), (Root, PropKey.str (JSStr.ofString "next"))] := by
    intro q hq
    have hq' : q ∈ (fpX.union ((ReactDispatchDiscrete.FPD S I).union ((ReactDispatchEvent.fpB d.env).union
        (ReactDispatchClick.fpPlug d.env)))).props := by simpa [Footprint.union] using hq
    rcases hpA q hq' with hTq | rfl | rfl
    · obtain ⟨o, k⟩ := q
      intro hm
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      all_goals exact hnT _ (by simp) hTq
    · simp
    · simp
  have hbb : ∀ q ∈ ((fpX.union ((ReactDispatchDiscrete.FPD S I).union ((ReactDispatchEvent.fpB d.env).union
      (ReactDispatchClick.fpPlug d.env)))).union {}).binds, q.2 ∉ [JSStr.ofString "ReactDOMSharedInternals", JSStr.ofString "ReactSharedInternals", JSStr.ofString "concurrentQueues", JSStr.ofString "concurrentQueuesIndex", JSStr.ofString "concurrentlyUpdatedLanes", JSStr.ofString "currentlyRenderingFiber", JSStr.ofString "didScheduleMicrotask", JSStr.ofString "dispatchSetStateInternal", JSStr.ofString "enqueueConcurrentHookUpdate", JSStr.ofString "enqueueUpdate$1", JSStr.ofString "ensureRootIsScheduled", JSStr.ofString "entangleTransitionUpdate", JSStr.ofString "executionContext", JSStr.ofString "firstScheduledRoot", JSStr.ofString "getRootForUpdatedFiber", JSStr.ofString "isRenderPhaseUpdate", JSStr.ofString "lastScheduledRoot", JSStr.ofString "markRootUpdated$1", JSStr.ofString "mightHavePendingSyncWork", JSStr.ofString "nestedUpdateCount", JSStr.ofString "objectIs", JSStr.ofString "requestUpdateLane", JSStr.ofString "resolveUpdatePriority", JSStr.ofString "scheduleImmediateRootScheduleTask", JSStr.ofString "scheduleMicrotask", JSStr.ofString "scheduleUpdateOnFiber", JSStr.ofString "workInProgressRoot"] := by
    intro q hq
    have hq' : q ∈ (fpX.union ((ReactDispatchDiscrete.FPD S I).union ((ReactDispatchEvent.fpB d.env).union
        (ReactDispatchClick.fpPlug d.env)))).binds := by simpa [Footprint.union] using hq
    exact names_avoid _ (hbA q hq').2
  obtain ⟨bK', hdK, hagK⟩ := declLike_frame hFall hHG hHGe
  have hKn : ∀ x, bK'[x]? = bK[x]? := fun x => hagK x (fun hm => hHne (hbA _ hm).1)
  rw [show ES.callDepth - 8 = ES.callDepth - 10 + 2 by decide]
  refine wp_mono (ReactOnClick.onClick_spec (n := ES.callDepth - 10) (K := 300)
    (P := fun v w1 _ => v = .undefined ∧ ∃ wD, Frame {} w3 wD ∧ ReactClick.Done wD w1 dD.env oG Root
      (numberBinOp .bitOr k_pl (F64.fin false 4503599627370496 (-51))) k_pe k_pc (ReactClick.fpClick dD.env A F Alt Root))
    (Nat.lt_of_lt_of_le hHo hFall.heap_le) (by rw [kind_frame hFall hHo]; exact hHk) (by omega) hHcode hHcls hHmode
    (Nat.lt_of_lt_of_le hHG hFall.envs_le) hdK (by rw [hKn]; exact hGn) hGnv (by rw [hKn]; exact hGs) hGsv
    (Nat.lt_of_lt_of_le hSF hFall.heap_le) (by rw [kind_frame hFall hSF]; exact hSFk) ?hD) ?post
  case hD =>
    intro w h1 hFw hfw
    obtain ⟨bG', wp', ep', cp', wt', et', ct', hC'⟩ := hC.frame (frame_trans hFall hFw) hsame hbb hpp
      (PropIs.frame hp hFw (Nat.lt_of_lt_of_le hC.hI hFall.heap_le) (by simp))
      (PropIs.frame hT hFw (Nat.lt_of_lt_of_le hC.hS hFall.heap_le) (by simp))
    rw [show ES.callDepth - 10 = ES.callDepth - 15 + 5 by decide, ← ha]
    refine wp_mono (ReactClick.click_builtin (hf := by omega) hC'.hlt hC'.hk hC'.hcode hC'.hcls hC'.hmode hC'.hG hC'.hGe hC'.hGL hC'.hGLv hC'.hGD hC'.hGDv hC'.hGI hC'.hGIv hC'.hGS hC'.hGSv hC'.hGE hC'.hGEv hC'.hGR hC'.hGRv hC'.hec hC'.hL hC'.hLk hC'.hLcode hC'.hLcls hC'.hLmode hC'.hLenv hC'.hR hC'.hRk hC'.hRcode hC'.hRcls hC'.hRmode hC'.hRenv hC'.hI hC'.hIk hC'.hIp hC'.hp hC'.hS hC'.hSk hC'.hST hC'.hD_lt hC'.hD_k hC'.hD_code hC'.hD_cls hC'.hD_mode hC'.hD_G hC'.hD_Ge hC'.hD_GI hC'.hD_GIv hC'.hD_I hC'.hD_Ik hC'.hD_Icode hC'.hD_Icls hC'.hD_Imode hC'.hD_Ienv hC'.hD_GC hC'.hD_GCv hC'.hD_F hC'.hD_Fk hC'.hD_Fa hC'.hD_Fl hC'.hD_X hC'.hD_Xk hC'.hD_Xl hC'.hD_lanes hC'.hD_Q hC'.hD_Qk hC'.hD_Qr hC'.hD_Qs hC'.hD_B hC'.hD_Bk hC'.hD_Bcode hC'.hD_Bcls hC'.hD_Bmode hC'.hD_A hC'.hD_GO hC'.hD_GOv hC'.hD_O hC'.hD_Ok hC'.hD_Otab hC'.hD_neq hC'.hD_GH hC'.hD_GHv hC'.hD_H hC'.hD_Hk hC'.hD_Hcode hC'.hD_Hcls hC'.hD_Hmode hC'.hD_Henv hC'.hD_GEU hC'.hD_GEUv hC'.hD_GGR hC'.hD_GGRv hC'.hD_EU hC'.hD_EUk hC'.hD_EUcode hC'.hD_EUcls hC'.hD_EUmode hC'.hD_EUenv hC'.hD_GA hC'.hD_GAv hC'.hD_GQI hC'.hD_GQIv hC'.hD_GQIm hC'.hD_GL hC'.hD_GLv hC'.hD_GLm hC'.hD_A' hC'.hD_Ak hC'.hD_A0 hC'.hD_A1 hC'.hD_A2 hC'.hD_A3 hC'.hD_AL hC'.hD_L4 hC'.hD_FA hC'.hD_XA hC'.hD_XF hC'.hD_GRo hC'.hD_GRk hC'.hD_GRcode hC'.hD_GRcls hC'.hD_GRmode hC'.hD_GRenv hC'.hD_GRA hC'.hD_GRF hC'.hD_GRX hC'.hD_GN hC'.hD_GNv hC'.hD_Fr hC'.hD_R hC'.hD_Rk hC'.hD_RA hC'.hD_RF hC'.hD_RX hC'.hD_Rr hC'.hD_Rt hC'.hD_Rs hC'.hD_GS hC'.hD_GSv hC'.hD_GT hC'.hD_GTv hC'.hD_So hC'.hD_Sk hC'.hD_To hC'.hD_Tk hC'.hD_SA hC'.hD_SF hC'.hD_SX hC'.hD_TA hC'.hD_TF hC'.hD_TX hC'.hK_code hC'.hK_cls hC'.hK_mode hC'.hK_GW hC'.hK_GWv hC'.hK_GM hC'.hK_GMv hC'.hK_GX hC'.hK_GXv hC'.hK_ec hC'.hK_GE hC'.hK_GEv hC'.hK_Mo hC'.hK_Mk hC'.hK_Mcode hC'.hK_Mcls hC'.hK_Mmode hC'.hK_Eo hC'.hK_Ek hC'.hK_ER hC'.hK_MR hC'.hK_p hC'.hK_R hC'.hK_Rk hC'.hK_Rc hC'.hK_Rp hC'.hK_Rs hC'.hK_Ri hC'.hK_Rw hC'.hK_Ecode hC'.hK_Ecls hC'.hK_Emode hC'.hK_Eenv hC'.hK_GF hC'.hK_GFm hC'.hK_GFv hC'.hK_GL hC'.hK_GLm hC'.hK_GLv hC'.hK_GP hC'.hK_GPm hC'.hK_GPv hC'.hK_GD hC'.hK_GDm hC'.hK_GDv hC'.hK_GS hC'.hK_GSv hC'.hK_So hC'.hK_Sk hC'.hK_SR hC'.hK_Rn hC'.hK_Scode hC'.hK_Scls hC'.hK_Smode hC'.hK_Senv hC'.hK_GQ hC'.hK_GQv hC'.hK_Qo hC'.hK_Qk hC'.hK_QR hC'.hK_P hC'.hK_env hC'.hX_MA hC'.hX_MF hC'.hX_MX hC'.hX_EA hC'.hX_EF hC'.hX_EX hC'.hX_SA hC'.hX_SF hC'.hX_SX hC'.hX_QA hC'.hX_QF hC'.hX_QX hC'.hX_RA hC'.hX_RF hC'.hX_RX hC'.hX_TR hC'.hT_code hC'.hT_cls hC'.hT_mode hC'.hT_p hC'.hfn hC'.hqj) ?_
    rintro v w1 h' ⟨hv, hDone⟩
    exact ⟨hv, w, hFw, hDone⟩
  case post =>
    rintro r w' h' ⟨w1, ⟨hv, wD, hFD, hDone⟩, hF1⟩
    have hDone' := ReactClick.done_bare rfl hDone hF1
    obtain ⟨_, _, _, _, _, _, _, _, hfr⟩ := hDone
    refine ⟨frame_mono (frame_trans (frame_trans hFD hfr) hF1) ?_ ?_ ?_, hv, wD, hDone'⟩
    · intro p hp; simpa [Footprint.union] using hp
    · intro p hp; simpa [Footprint.union] using hp
    · intro hj; simp [Footprint.union, ReactClick.fpClick] at hj

end

end ReactClickHandler
