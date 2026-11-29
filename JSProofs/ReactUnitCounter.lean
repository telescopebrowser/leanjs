import JSProofs.ReactBeginCounter
import JSProofs.ReactUnitButton

/-!
# performUnitOfWork on the counter's fiber (zippy docs/react-proofs.md)

`performUnitOfWork(counter)` in the click's render: the counter's `beginWork` (`ReactBeginCounter.click_spec`: its
component re-rendered with the new count) returns the button fiber, the counter's props are memoized, and the button
fiber becomes `workInProgress`. The post carries the button fiber's state and the new props' text.
`counter_unit_spec_c` is the form composition uses (`FactsComposeRender`).
-/

open ES ES.M HostRuns Logic ReactReducer ReactUpdateReducer ReactUseState ReactCounter ReactRenderHooks ReactBeginCounter
open Std (HashMap)

namespace ReactUnitCounter

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

set_option linter.unusedVariables false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
/-- **`performUnitOfWork(counter)`**: the next unit is the button fiber. Its callees are contracts (`facts_compose`
composes it). -/
theorem counter_unit_spec_c {n : Nat}
    {h : σ}
    {s : State}
    {fPU : ObjId}
    {dPU : FuncData}
    {tPU : Value}
    {bdBW bdEL bdWIP : Binding}
    {wv : Value}
    {aw' ae' ac' : Bool}
    {mpv : Value}
    {mpe' mpc' : Bool}
    {fo : ObjId}
    {d : FuncData}
    {bG : HashMap JSStr Binding}
    {oG : Option EnvId}
    {fD : ObjId}
    {dD : FuncData}
    {fS : ObjId}
    {RSI : ObjId}
    {HD : ObjId}
    {dS : FuncData}
    {bR : HashMap JSStr Binding}
    {oR : Option EnvId}
    {fK : ObjId}
    {IR : ObjId}
    {IJ : ObjId}
    {fJ : ObjId}
    {AP : ObjId}
    {fV : ObjId}
    {fN : ObjId}
    {AIP : ObjId}
    {IP : ObjId}
    {OP : ObjId}
    {dK : FuncData}
    {dJ : FuncData}
    {vT : Value}
    {P : Value}
    {ms1 : Value}
    {vH0 : Value}
    {vCO : Value}
    {uq : Value}
    {ln : Value}
    {tRW : Value}
    {fF : ObjId}
    {fRW : ObjId}
    {dF : FuncData}
    {dRW : FuncData}
    {bdHU : Binding}
    {bdRSd : Binding}
    {bdDP : Binding}
    {bdFR : Binding}
    {bdCO : Binding}
    {bdDS : Binding}
    {bdTI : Binding}
    {bdTS : Binding}
    {uw : Bool}
    {ue : Bool}
    {uc : Bool}
    {lw : Bool}
    {le : Bool}
    {lc : Bool}
    {nw' : Bool}
    {ne' : Bool}
    {nc' : Bool}
    {bA : HashMap JSStr Binding}
    {bJ : HashMap JSStr Binding}
    {oA : Option EnvId}
    {oJ : Option EnvId}
    {bdIR : Binding}
    {bdIJ : Binding}
    {bdT : Binding}
    {bdV : BuiltinData}
    {bdN : BuiltinData}
    {xE : F64}
    {irw : Bool}
    {ire : Bool}
    {irc : Bool}
    {ijw : Bool}
    {ije : Bool}
    {ijc : Bool}
    {pw : Bool}
    {pe : Bool}
    {pc : Bool}
    {nnw : Bool}
    {nne : Bool}
    {nnc : Bool}
    {bdRSI : Binding}
    {rw : Bool}
    {re : Bool}
    {rc : Bool}
    {uw_2 : Bool}
    {ue' : Bool}
    {uc_2 : Bool}
    {bdU : Binding}
    {bdB : Binding}
    {bdC : Binding}
    {bdW : Binding}
    {bdF : Binding}
    {bdUW : Binding}
    {bdUR : Binding}
    {bdRL : Binding}
    {bdCE : Binding}
    {bdSD : Binding}
    {bdDR : Binding}
    {bdIs : Binding}
    {bdIsb : BuiltinData}
    {fW : ObjId}
    {fR : ObjId}
    {fIs : ObjId}
    {fBS : ObjId}
    {dBS : FuncData}
    {C1 : ObjId}
    {C0 : ObjId}
    {H0 : ObjId}
    {Q : ObjId}
    {U : ObjId}
    {dW : FuncData}
    {dR : FuncData}
    {r : Value}
    {ms : Value}
    {bs : Value}
    {vE : Value}
    {a : Value}
    {dv : Value}
    {aw : Bool}
    {ae : Bool}
    {ac : Bool}
    {me : Bool}
    {mc : Bool}
    {nw : Bool}
    {ne : Bool}
    {nc : Bool}
    {w1 : Bool}
    {e1 : Bool}
    {c1 : Bool}
    {w2 : Bool}
    {e2 : Bool}
    {c2 : Bool}
    {e3 : Bool}
    {c3 : Bool}
    {w4 : Bool}
    {e4 : Bool}
    {c4 : Bool}
    {qp : Bool × Bool × Bool}
    {qr : Bool × Bool × Bool}
    {ql : Bool × Bool × Bool}
    {qd : Bool × Bool × Bool}
    {ul : Bool × Bool × Bool}
    {ur : Bool × Bool × Bool}
    {ua : Bool × Bool × Bool}
    {ue_2 : Bool × Bool × Bool}
    {uv : Bool × Bool × Bool}
    {un : Bool × Bool × Bool}
    {r_fo : ObjId}
    {r_d : FuncData}
    {fU : ObjId}
    {dU : FuncData}
    {r_bR : HashMap JSStr Binding}
    {bdCW : Binding}
    {H : ObjId}
    {X : ObjId}
    {fl : F64}
    {vHT : Value}
    {vCL : Value}
    {vL : Value}
    {vC : Value}
    {vMP : Value}
    {vMS : Value}
    {vUQ : Value}
    {vI : Value}
    {vR : Value}
    {vRC : Value}
    {o0 : Value}
    {o1 : Value}
    {o2 : Value}
    {o3 : Value}
    {o4 : Value}
    {o5 : Value}
    {o6 : Value}
    {o7 : Value}
    {o8 : Value}
    {o9 : Value}
    {o10 : Value}
    {o11 : Value}
    {o12 : Value}
    {o13 : Value}
    {o14 : Value}
    {o15 : Value}
    {r0w : Bool}
    {r0e : Bool}
    {r0c : Bool}
    {r1w : Bool}
    {r1e : Bool}
    {r1c : Bool}
    {r2w : Bool}
    {r2e : Bool}
    {r2c : Bool}
    {r3w : Bool}
    {r3e : Bool}
    {r3c : Bool}
    {r4w : Bool}
    {r4e : Bool}
    {r4c : Bool}
    {r5w : Bool}
    {r5e : Bool}
    {r5c : Bool}
    {r6w : Bool}
    {r6e : Bool}
    {r6c : Bool}
    {r7w : Bool}
    {r7e : Bool}
    {r7c : Bool}
    {r8w : Bool}
    {r8e : Bool}
    {r8c : Bool}
    {r9w : Bool}
    {r9e : Bool}
    {r9c : Bool}
    {r10w : Bool}
    {r10e : Bool}
    {r10c : Bool}
    {r11w : Bool}
    {r11e : Bool}
    {r11c : Bool}
    {r12w : Bool}
    {r12e : Bool}
    {r12c : Bool}
    {r13w : Bool}
    {r13e : Bool}
    {r13c : Bool}
    {e0 : Bool}
    {c0 : Bool}
    {r_e1 : Bool}
    {r_c1 : Bool}
    {r_e2 : Bool}
    {r_c2 : Bool}
    {r_e3 : Bool}
    {r_c3 : Bool}
    {r_e4 : Bool}
    {r_c4 : Bool}
    {e5 : Bool}
    {c5 : Bool}
    {e6 : Bool}
    {c6 : Bool}
    {e7 : Bool}
    {c7 : Bool}
    {e8 : Bool}
    {c8 : Bool}
    {e9 : Bool}
    {c9 : Bool}
    {e10 : Bool}
    {c10 : Bool}
    {e11 : Bool}
    {c11 : Bool}
    {e12 : Bool}
    {c12 : Bool}
    {e13 : Bool}
    {c13 : Bool}
    {e14 : Bool}
    {c14 : Bool}
    {e15 : Bool}
    {c15 : Bool}
    {fI : ObjId}
    {fDel : ObjId}
    {fPl : ObjId}
    {fCR : ObjId}
    {dI : FuncData}
    {dDel : FuncData}
    {dPl : FuncData}
    {dCR : FuncData}
    {vFr : Value}
    {bdDel : Binding}
    {bdUF : Binding}
    {bdPl : Binding}
    {bdST : Binding}
    {bdFr : Binding}
    {bdEl : Binding}
    {bdCR : Binding}
    {ew : Bool}
    {ee : Bool}
    {ec : Bool}
    {kw : Bool}
    {ke : Bool}
    {kc : Bool}
    {yw : Bool}
    {ye : Bool}
    {yc : Bool}
    {r_pw : Bool}
    {r_pe : Bool}
    {r_pc : Bool}
    {bkw : Bool}
    {bke : Bool}
    {bkc : Bool}
    {bew : Bool}
    {bee : Bool}
    {bec : Bool}
    {r_aw : Bool}
    {r_ae : Bool}
    {r_ac : Bool}
    {rew : Bool}
    {rec : Bool}
    {rv0 : Value}
    {r_fR : ObjId}
    {r_dR : FuncData}
    {bdRI : Binding}
    {r_bdT : Binding}
    {r_bdTS : Binding}
    {fC : ObjId}
    {dC : FuncData}
    {bdRCF : Binding}
    {c0w : Bool}
    {c0e : Bool}
    {c0c : Bool}
    {cw : Bool}
    {cc : Bool}
    {ch0 : Value}
    {fUF : ObjId}
    {fP : ObjId}
    {fCD : ObjId}
    {dUF : FuncData}
    {dP : FuncData}
    {dCD : FuncData}
    {fl1 : F64}
    {bdP : Binding}
    {bdRWb : Binding}
    {bdCD : Binding}
    {bdRCb : Binding}
    {bdHy : Binding}
    {bdF1 : Binding}
    {bdL1 : Binding}
    {bdLI : Binding}
    {dpw : Bool}
    {dpe : Bool}
    {dpc : Bool}
    {fw : Bool}
    {fe : Bool}
    {fc : Bool}
    {fB : ObjId}
    {fCS : ObjId}
    {dB : FuncData}
    {dCS : FuncData}
    {tB : Value}
    {bdCS : Binding}
    {bdUFb : Binding}
    {Pp : ObjId}
    {f0 : F64}
    {mpw : Bool}
    {mpe : Bool}
    {mpc : Bool}
    {ppw : Bool}
    {ppe : Bool}
    {ppc : Bool}
    {c0lw : Bool}
    {c0le : Bool}
    {c0lc : Bool}
    {c0fw : Bool}
    {c0fe : Bool}
    {c0fc : Bool}
    {tgw : Bool}
    {tge : Bool}
    {tgc : Bool}
    {tyw : Bool}
    {tye : Bool}
    {tyc : Bool}
    (hPUo : fPU < s.heap.size)
    (hPUk : (s.objEntry fPU).kind = .func dPU)
    (hPUf : 560 ≤ s.fuel)
    (hPUcode : dPU.code = PUWGen.performUnitOfWork_func)
    (hPUcls : dPU.isClassCtor = false)
    (hPUmode : dPU.thisMode = .strict)
    (hPUenv : dPU.env = d.env)
    (hGBW : bG[JSStr.ofString "beginWork"]? = some bdBW)
    (hGBWv : bdBW.value = some (.obj fB))
    (hGEL : bG[JSStr.ofString "entangledRenderLanes"]? = some bdEL)
    (hGELv : bdEL.value = some two)
    (hGWIP : bG[JSStr.ofString "workInProgress"]? = some bdWIP)
    (hGWIPm : bdWIP.mutable = true)
    (hGWIPi : bdWIP.value = some wv)
    (hWIPfp : (d.env, JSStr.ofString "workInProgress") ∉ (fpB d.env C1 H0 Q RSI X).binds)
    (hC1alt : (s.objEntry C1).props.get? (.str "alternate") = some (.data (.obj C0) aw' ae' ac'))
    (hC1mp : (s.objEntry C1).props.get? (.str "memoizedProps") = some (.data mpv true mpe' mpc'))
    (hC1fp : ∀ k, k ∈ [PropKey.str (JSStr.ofString "alternate"), .str "pendingProps", .str "memoizedProps"] → (C1, k) ∉ (fpB d.env C1 H0 Q RSI X).props)
    (dXC1 : X ≠ C1)
    (dPC1 : fPU ≠ C1)
    (hf : 520 ≤ s.fuel)
    (hG : d.env < s.envs.size)
    (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hC1 : C1 < s.heap.size)
    (hC1k : (s.objEntry C1).kind.isPlain = true)
    (hrBS : r = .obj fBS)
    (dBS1 : C1 ≠ fBS)
    (dBS2 : fBS ≠ H0)
    (dBS3 : fBS ≠ Q)
    (dBS4 : fBS ≠ U)
    (d1 : C1 ≠ C0)
    (d2 : C1 ≠ H0)
    (d3 : C1 ≠ Q)
    (d4 : C1 ≠ U)
    (d5 : C1 ≠ fIs)
    (d6 : C1 ≠ fR)
    (d7 : H0 ≠ Q)
    (d8 : H0 ≠ U)
    (d9 : Q ≠ U)
    (d10 : fIs ≠ H0)
    (d11 : fIs ≠ Q)
    (d12 : fIs ≠ U)
    (dAP : AP ≠ C1 ∧ AP ≠ H0 ∧ AP ≠ Q)
    (dfV : fV ≠ C1 ∧ fV ≠ H0 ∧ fV ≠ Q)
    (dAIP : AIP ≠ C1 ∧ AIP ≠ H0 ∧ AIP ≠ Q)
    (dfN : fN ≠ C1 ∧ fN ≠ H0 ∧ fN ≠ Q)
    (dIP : IP ≠ C1 ∧ IP ≠ H0 ∧ IP ≠ Q)
    (dOP : OP ≠ C1 ∧ OP ≠ H0 ∧ OP ≠ Q)
    (dIJ : IJ ≠ C1 ∧ IJ ≠ H0 ∧ IJ ≠ Q)
    (dfJ : fJ ≠ C1 ∧ fJ ≠ H0 ∧ fJ ≠ Q)
    (hKd : dK.env ≠ d.env)
    (hJd : dJ.env ≠ d.env)
    (hdist : ∀ X ∈ [fo, fW, fR, fIs, fBS, C0, H0, Q, U, fD, HD, fS, IR, IJ, fJ, AP, fV, AIP, fN, IP, OP, fK, fF], X ≠ C1 ∧ X ≠ RSI)
    (dRC : RSI ≠ C1)
    (hSd : dS.env ≠ d.env)
    (dFH : fF ≠ H0 ∧ fF ≠ Q)
    (dRQ : RSI ≠ Q)
    (rhU : fU < s.heap.size)
    (rhUk : (s.objEntry fU).kind = .func dU)
    (rhUcode : dU.code = CCRGen.useFiber_func)
    (rhUcls : dU.isClassCtor = false)
    (rhUmode : dU.thisMode = .strict)
    (rhE : dU.env < s.envs.size)
    (rhEe : Scope.declLike? (s.envEntry dU.env) = some (r_bR, some d.env))
    (rhEn : r_bR[JSStr.ofString "createWorkInProgress"]? = none)
    (rhGC : bG[JSStr.ofString "createWorkInProgress"]? = some bdCW)
    (rhGCv : bdCW.value = some (.obj r_fo))
    (rhlt : r_fo < s.heap.size)
    (rhk : (s.objEntry r_fo).kind = .func r_d)
    (rhf : 170 ≤ s.fuel)
    (rhcode : r_d.code = CWIPGen.createWorkInProgress_func)
    (rhcls : r_d.isClassCtor = false)
    (rhmode : r_d.thisMode = .strict)
    (rhH : H < s.heap.size)
    (rhHk : (s.objEntry H).kind.isPlain = true)
    (rhX : X < s.heap.size)
    (rhXk : (s.objEntry X).kind.isPlain = true)
    (rhHX : H ≠ X)
    (rhHa : (s.objEntry H).props.get? (.str "alternate") = some (.data (.obj X) r11w r11e r11c))
    (rhHf : (s.objEntry H).props.get? (.str "flags") = some (.data (.num fl) r12w r12e r12c))
    (rhHd : (s.objEntry H).props.get? (.str "dependencies") = some (.data .null r13w r13e r13c))
    (rhH_type : (s.objEntry H).props.get? (.str "type") = some (.data vHT r0w r0e r0c))
    (rhH_childLanes : (s.objEntry H).props.get? (.str "childLanes") = some (.data vCL r1w r1e r1c))
    (rhH_lanes : (s.objEntry H).props.get? (.str "lanes") = some (.data vL r2w r2e r2c))
    (rhH_child : (s.objEntry H).props.get? (.str "child") = some (.data vC r3w r3e r3c))
    (rhH_memoizedProps : (s.objEntry H).props.get? (.str "memoizedProps") = some (.data vMP r4w r4e r4c))
    (rhH_memoizedState : (s.objEntry H).props.get? (.str "memoizedState") = some (.data vMS r5w r5e r5c))
    (rhH_updateQueue : (s.objEntry H).props.get? (.str "updateQueue") = some (.data vUQ r6w r6e r6c))
    (rhH_sibling : (s.objEntry H).props.get? (.str "sibling") = some (.data .null r7w r7e r7c))
    (rhH_index : (s.objEntry H).props.get? (.str "index") = some (.data vI r8w r8e r8c))
    (rhH_ref : (s.objEntry H).props.get? (.str "ref") = some (.data vR r9w r9e r9c))
    (rhH_refCleanup : (s.objEntry H).props.get? (.str "refCleanup") = some (.data vRC r10w r10e r10c))
    (rhX_pendingProps : (s.objEntry X).props.get? (.str "pendingProps") = some (.data o0 true e0 c0))
    (rhX_type : (s.objEntry X).props.get? (.str "type") = some (.data o1 true r_e1 r_c1))
    (rhX_flags : (s.objEntry X).props.get? (.str "flags") = some (.data o2 true r_e2 r_c2))
    (rhX_subtreeFlags : (s.objEntry X).props.get? (.str "subtreeFlags") = some (.data o3 true r_e3 r_c3))
    (rhX_deletions : (s.objEntry X).props.get? (.str "deletions") = some (.data o4 true r_e4 r_c4))
    (rhX_childLanes : (s.objEntry X).props.get? (.str "childLanes") = some (.data o5 true e5 c5))
    (rhX_lanes : (s.objEntry X).props.get? (.str "lanes") = some (.data o6 true e6 c6))
    (rhX_child : (s.objEntry X).props.get? (.str "child") = some (.data o7 true e7 c7))
    (rhX_memoizedProps : (s.objEntry X).props.get? (.str "memoizedProps") = some (.data o8 true e8 c8))
    (rhX_memoizedState : (s.objEntry X).props.get? (.str "memoizedState") = some (.data o9 true e9 c9))
    (rhX_updateQueue : (s.objEntry X).props.get? (.str "updateQueue") = some (.data o10 true e10 c10))
    (rhX_dependencies : (s.objEntry X).props.get? (.str "dependencies") = some (.data o11 true e11 c11))
    (rhX_sibling : (s.objEntry X).props.get? (.str "sibling") = some (.data o12 true e12 c12))
    (rhX_index : (s.objEntry X).props.get? (.str "index") = some (.data o13 true e13 c13))
    (rhX_ref : (s.objEntry X).props.get? (.str "ref") = some (.data o14 true e14 c14))
    (rhX_refCleanup : (s.objEntry X).props.get? (.str "refCleanup") = some (.data o15 true e15 c15))
    (rhI : fI < s.heap.size)
    (rhIk : (s.objEntry fI).kind = .func dI)
    (rhIcode : dI.code = CCRGen.reconcileChildFibersImpl_func)
    (rhIcls : dI.isClassCtor = false)
    (rhImode : dI.thisMode = .strict)
    (rhIenv : dI.env = dU.env)
    (rhRDel : r_bR[JSStr.ofString "deleteRemainingChildren"]? = some bdDel)
    (rhRDelv : bdDel.value = some (.obj fDel))
    (rhDel : fDel < s.heap.size)
    (rhDelk : (s.objEntry fDel).kind = .func dDel)
    (rhDelcode : dDel.code = CCRGen.deleteRemainingChildren_func)
    (rhDelcls : dDel.isClassCtor = false)
    (rhDelmode : dDel.thisMode = .strict)
    (rhDelenv : dDel.env = dU.env)
    (rhRUF : r_bR[JSStr.ofString "useFiber"]? = some bdUF)
    (rhRUFv : bdUF.value = some (.obj fU))
    (rhRPl : r_bR[JSStr.ofString "placeSingleChild"]? = some bdPl)
    (rhRPlv : bdPl.value = some (.obj fPl))
    (rhPl : fPl < s.heap.size)
    (rhPlk : (s.objEntry fPl).kind = .func dPl)
    (rhPlcode : dPl.code = CCRGen.placeSingleChild_func)
    (rhPlcls : dPl.isClassCtor = false)
    (rhPlmode : dPl.thisMode = .strict)
    (rhPlenv : dPl.env = dU.env)
    (rhRST : r_bR[JSStr.ofString "shouldTrackSideEffects"]? = some bdST)
    (rhRSTv : bdST.value = some (.bool true))
    (rhRnF : r_bR[JSStr.ofString "REACT_FRAGMENT_TYPE"]? = none)
    (rhRnE : r_bR[JSStr.ofString "REACT_ELEMENT_TYPE"]? = none)
    (rhRnC : r_bR[JSStr.ofString "coerceRef"]? = none)
    (rhGFr : bG[JSStr.ofString "REACT_FRAGMENT_TYPE"]? = some bdFr)
    (rhGFrv : bdFr.value = some vFr)
    (rhGEl : bG[JSStr.ofString "REACT_ELEMENT_TYPE"]? = some bdEl)
    (rhGElv : bdEl.value = some vT)
    (rhFrs : ∃ i, vFr = .sym i)
    (rhEls : ∃ i, vT = .sym i)
    (rhFrEl : vFr ≠ vT)
    (rhGCR : bG[JSStr.ofString "coerceRef"]? = some bdCR)
    (rhGCRv : bdCR.value = some (.obj fCR))
    (rhCR : fCR < s.heap.size)
    (rhCRk : (s.objEntry fCR).kind = .func dCR)
    (rhCRcode : dCR.code = CRGen.coerceRef_func)
    (rhCRcls : dCR.isClassCtor = false)
    (rhCRmode : dCR.thisMode = .strict)
    (rhHkey : (s.objEntry H).props.get? (.str "key") = some (.data .null bkw bke bkc))
    (rhHet : (s.objEntry H).props.get? (.str "elementType") = some (.data (.str (JSStr.ofString "button")) bew bee bec))
    (rhXa : (s.objEntry X).props.get? (.str "alternate") = some (.data (.obj H) r_aw r_ae r_ac))
    (rhXret : (s.objEntry X).props.get? (.str "return") = some (.data rv0 true rew rec))
    (rhdX : ∀ Y ∈ [fCR, fPl, OP], Y ≠ X)
    (rhR : r_fR < s.heap.size)
    (rhRk : (s.objEntry r_fR).kind = .func r_dR)
    (rhRcode : r_dR.code = CCRGen.fn34_func)
    (rhRcls : r_dR.isClassCtor = false)
    (rhRmode : r_dR.thisMode = .strict)
    (rhRenv : r_dR.env = dU.env)
    (rhRRI : r_bR[JSStr.ofString "reconcileChildFibersImpl"]? = some bdRI)
    (rhRRIv : bdRI.value = some (.obj fI))
    (rhRnT : r_bR[JSStr.ofString "thenableIndexCounter$1"]? = none)
    (rhRnS : r_bR[JSStr.ofString "thenableState$1"]? = none)
    (rhGT : bG[JSStr.ofString "thenableIndexCounter$1"]? = some r_bdT)
    (rhGTm : r_bdT.mutable = true)
    (rhGTi : r_bdT.value.isSome = true)
    (rhGS : bG[JSStr.ofString "thenableState$1"]? = some r_bdTS)
    (rhGSm : r_bdTS.mutable = true)
    (rhGSi : r_bdTS.value.isSome = true)
    (rhgU : d.env ≠ dU.env)
    (rhRC : fC < s.heap.size)
    (rhRCk : (s.objEntry fC).kind = .func dC)
    (rhRCcode : dC.code = RChGen.reconcileChildren_func)
    (rhRCcls : dC.isClassCtor = false)
    (rhRCmode : dC.thisMode = .strict)
    (rhRCenv : dC.env = d.env)
    (rhGRCF : bG[JSStr.ofString "reconcileChildFibers"]? = some bdRCF)
    (rhGRCFv : bdRCF.value = some (.obj r_fR))
    (rhC0c : (s.objEntry C0).props.get? (.str "child") = some (.data (.obj H) c0w c0e c0c))
    (rhRFc : (s.objEntry C1).props.get? (.str "child") = some (.data ch0 true cw cc))
    (rhRFX : C1 ≠ X)
    (hdW : ∀ Y ∈ [r_fo, fU, fI, fDel, fPl, fCR, r_fR, fC, H, X, fCD, C0], Y ≠ C1 ∧ Y ≠ H0 ∧ Y ≠ Q ∧ Y ≠ RSI)
    (hdUe : dU.env ≠ d.env)
    (hBW : fB < s.heap.size)
    (hBWk : (s.objEntry fB).kind = .func dB)
    (hPp : P = .obj Pp)
    (hC1pp : (s.objEntry C1).props.get? (.str "pendingProps") = some (.data (.obj Pp) ppw ppe ppc))
    (dUFC1 : fUF ≠ C1)
    (hcBW : ∀ w h1, Frame {} s w → 520 ≤ w.fuel →
      WP eng answer (n + 8) h1 (callImpl eng (.obj fB) .undefined #[.obj C0, .obj C1, two]) w fun v w' h' =>
        ∃ C : ObjId, v = .obj X ∧ Frame (fpB d.env C1 H0 Q RSI X) w w' ∧ w.fuel ≤ w'.fuel + 530 ∧ h' = h1 ∧ w'.realm = w.realm ∧ (w'.objEntry X).props.get? (.str "pendingProps") = some (.data (.obj C) true e0 c0) ∧ (w'.objEntry X).props.get? (.str "type") = some (.data (vHT) true r_e1 r_c1) ∧ (w'.objEntry X).props.get? (.str "flags") = some (.data (.num (numberBinOp .bitAnd fl (F64.fin false 5062151534280704 (-22)))) true r_e2 r_c2) ∧ (w'.objEntry X).props.get? (.str "subtreeFlags") = some (.data (.num (F64.fin false 0 (-1074))) true r_e3 r_c3) ∧ (w'.objEntry X).props.get? (.str "deletions") = some (.data (.null) true r_e4 r_c4) ∧ (w'.objEntry X).props.get? (.str "childLanes") = some (.data (vCL) true e5 c5) ∧ (w'.objEntry X).props.get? (.str "lanes") = some (.data (vL) true e6 c6) ∧ (w'.objEntry X).props.get? (.str "child") = some (.data (vC) true e7 c7) ∧ (w'.objEntry X).props.get? (.str "memoizedProps") = some (.data (vMP) true e8 c8) ∧ (w'.objEntry X).props.get? (.str "memoizedState") = some (.data (vMS) true e9 c9) ∧ (w'.objEntry X).props.get? (.str "updateQueue") = some (.data (vUQ) true e10 c10) ∧ (w'.objEntry X).props.get? (.str "dependencies") = some (.data (.null) true e11 c11) ∧ (w'.objEntry X).props.get? (.str "sibling") = some (.data .null true e12 c12) ∧ (w'.objEntry X).props.get? (.str "index") = some (.data (.num (F64.fin false 0 (-1074))) true e13 c13) ∧ (w'.objEntry X).props.get? (.str "ref") = some (.data .null true e14 c14) ∧ (w'.objEntry X).props.get? (.str "refCleanup") = some (.data (vRC) true e15 c15) ∧ (w'.objEntry X).props.get? (.str "return") = some (.data (.obj C1) true rew rec) ∧ (w'.objEntry C1).props.get? (.str "child") = some (.data (.obj X) true cw cc) ∧ (w'.objEntry C).props.get? (.str "children") = some (.data (.str (JSStr.ofString "Count: " ++ numberToJSStr xE ++ JSStr.ofString "")) true true true) ∧ (w'.objEntry C1).props.get? (.str "lanes") = some (.data (.num (F64.fin false 0 (-1074))) true lw lc) ∧ (w'.objEntry C1).props.get? (.str "flags") = some (.data (.num (numberBinOp .bitOr fl1 (F64.fin false 4503599627370496 (-52)))) true fe fc) ∧ (w'.objEntry RSI).props.get? (.str "H") = some (.data vCO true re rc) ∧ (w'.objEntry C).kind.isPlain = true ∧ C < w'.heap.size ∧ w.heap.size ≤ C ∧ (∃ F, ReactNewProps.NewProps w' C F OP (JSStr.ofString "Count: " ++ numberToJSStr xE ++ JSStr.ofString "")) ∧ ∃ bm, Scope.declLike? (w'.envEntry d.env) = some (bm, oG) ∧ (∃ bd, bm[JSStr.ofString "didReceiveUpdate"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true) ∧ (∃ bd, bm[JSStr.ofString "thenableIndexCounter$1"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true) ∧ ∃ bd, bm[JSStr.ofString "thenableState$1"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true ∧ (∃ bd, bm[JSStr.ofString "lastContextDependency"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true) ∧ (∃ bd, bm[JSStr.ofString "currentlyRenderingFiber$1"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true)) :
    WP eng answer (n + 9) h (callImpl eng (.obj fPU) tPU #[.obj C1]) s fun v w h' =>
      v = .undefined ∧ Frame (Logic.Footprint.union (fpB d.env C1 H0 Q RSI X) ⟨[(d.env, "workInProgress")], [(C1, .str "memoizedProps")], false⟩) s w ∧ s.fuel ≤ w.fuel + 560 ∧ h' = h ∧
      (∃ bm, Scope.declLike? (w.envEntry d.env) = some (bm, oG) ∧ (∃ bd, bm[JSStr.ofString "workInProgress"]? = some bd ∧
        bd.value = some (.obj X) ∧ bd.mutable = true) ∧
        (∃ bd, bm[JSStr.ofString "didReceiveUpdate"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true) ∧
        (∃ bd, bm[JSStr.ofString "thenableIndexCounter$1"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true) ∧
        ∃ bd, bm[JSStr.ofString "thenableState$1"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true ∧
        (∃ bd, bm[JSStr.ofString "lastContextDependency"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true) ∧
        (∃ bd, bm[JSStr.ofString "currentlyRenderingFiber$1"]? = some bd ∧ bd.mutable = true ∧ bd.value.isSome = true)) ∧
      ∃ C : ObjId,
      (w.objEntry X).props.get? (.str "pendingProps") = some (.data (.obj C) true e0 c0) ∧
      (w.objEntry X).props.get? (.str "type") = some (.data (vHT) true r_e1 r_c1) ∧
      (w.objEntry X).props.get? (.str "flags") = some (.data (.num (numberBinOp .bitAnd fl (F64.fin false 5062151534280704 (-22)))) true r_e2 r_c2) ∧
      (w.objEntry X).props.get? (.str "subtreeFlags") = some (.data (.num (F64.fin false 0 (-1074))) true r_e3 r_c3) ∧
      (w.objEntry X).props.get? (.str "deletions") = some (.data (.null) true r_e4 r_c4) ∧
      (w.objEntry X).props.get? (.str "childLanes") = some (.data (vCL) true e5 c5) ∧
      (w.objEntry X).props.get? (.str "lanes") = some (.data (vL) true e6 c6) ∧
      (w.objEntry X).props.get? (.str "child") = some (.data (vC) true e7 c7) ∧
      (w.objEntry X).props.get? (.str "memoizedProps") = some (.data (vMP) true e8 c8) ∧
      (w.objEntry X).props.get? (.str "memoizedState") = some (.data (vMS) true e9 c9) ∧
      (w.objEntry X).props.get? (.str "updateQueue") = some (.data (vUQ) true e10 c10) ∧
      (w.objEntry X).props.get? (.str "dependencies") = some (.data (.null) true e11 c11) ∧
      (w.objEntry X).props.get? (.str "sibling") = some (.data .null true e12 c12) ∧
      (w.objEntry X).props.get? (.str "index") = some (.data (.num (F64.fin false 0 (-1074))) true e13 c13) ∧
      (w.objEntry X).props.get? (.str "ref") = some (.data .null true e14 c14) ∧
      (w.objEntry X).props.get? (.str "refCleanup") = some (.data (vRC) true e15 c15) ∧
      (w.objEntry X).props.get? (.str "return") = some (.data (.obj C1) true rew rec) ∧
      (w.objEntry C1).props.get? (.str "child") = some (.data (.obj X) true cw cc) ∧
      (w.objEntry C).props.get? (.str "children") =
        some (.data (.str (JSStr.ofString "Count: " ++ numberToJSStr xE ++ JSStr.ofString "")) true true true) ∧
      (w.objEntry C1).props.get? (.str "lanes") = some (.data (.num (F64.fin false 0 (-1074))) true lw lc) ∧
      (w.objEntry C1).props.get? (.str "flags") = some (.data (.num (numberBinOp .bitOr fl1 (F64.fin false 4503599627370496 (-52)))) true fe fc) ∧
      -- (`unitOfWork.memoizedProps = unitOfWork.pendingProps`)
      (w.objEntry C1).props.get? (.str "memoizedProps") = some (.data (.obj Pp) true mpe' mpc') ∧
      (w.objEntry RSI).props.get? (.str "H") = some (.data vCO true re rc) ∧
      (w.objEntry C).kind.isPlain = true ∧ C < w.heap.size ∧ s.heap.size ≤ C ∧
      ∃ F, ReactNewProps.NewProps w C F OP (JSStr.ofString "Count: " ++ numberToJSStr xE ++ JSStr.ofString "") := by
  subst hrBS
  apply wp_callGen PUWGen.performUnitOfWork_eq (by decide) hPUo hPUk (by omega) hPUcls hPUmode
    (by rw [hPUcode]; rfl) (by rw [hPUcode]; rfl) (ReactUnitButton.simpleP dPU hPUcode) (by rw [hPUcode]; rfl)
    (by rw [hPUcode]; rfl)
  have pP_n : dPU.code.info.fdi.paramNames = #[JSStr.ofString "unitOfWork"] := by rw [hPUcode]; rfl
  have pP_v : dPU.code.info.fdi.varNames = #[JSStr.ofString "next"] := by rw [hPUcode]; rfl
  have pP_l : FDI.lexDecls dPU = #[] := by simp [FDI.lexDecls, hPUcode, PUWGen.performUnitOfWork_func, Func.info]
  have pP_a : dPU.code.isAsync = false := by rw [hPUcode]; rfl
  have pP_ne : s.envs.size ≠ d.env := Nat.ne_of_gt hG
  have pP_G1 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  clear hPUcode
  simp only [PUWGen.performUnitOfWork]
  js [pP_n, pP_v, pP_l, pP_a, hPUenv, hG, pP_G1, pP_ne, Ne.symm pP_ne, hGe, hGBW, hGBWv, hBW, hBWk, hC1, hC1k, hC1alt, hGEL, hGELv,
    FDI.fdiCtx, Sem.inner]
  -- (`beginWork(unitOfWork.alternate, unitOfWork, entangledRenderLanes)`)
  refine ⟨by js_norm [CallableC, hBW, hBWk], ?_⟩
  refine ReactReconcileFibers.wp_gen_state fun St hSt => ?_
  have gZ1 : s.heap.size ≤ St.heap.size := by rw [hSt]; js_norm; try exact Nat.le_refl _
  have gK1 : ∀ o, o < s.heap.size → (St.objEntry o).kind = (s.objEntry o).kind := by intro o ho; rw [hSt]; js_norm
  have gP1 : ∀ o k, (o, k) ∉ ([] : List (ObjId × PropKey)) → o < s.heap.size →
      (St.objEntry o).props.get? k = (s.objEntry o).props.get? k := by intro o k _ ho; rw [hSt]; js_norm
  have gE1 : s.envs.size ≤ St.envs.size := by rw [hSt]; js_norm; omega
  have gE1' : St.envs.size = s.envs.size + 1 := by rw [hSt]; js_norm
  have gF1 : 550 ≤ St.fuel := by rw [hSt]; js_norm; omega
  have gFe1 : s.fuel ≤ St.fuel + 10 := by rw [hSt]; js_norm; omega
  have gG1 : Scope.declLike? (St.envEntry d.env) = some (bG, oG) := by
    rw [hSt]; js_norm [hG, pP_G1, pP_ne, Ne.symm pP_ne, hGe]
  have gR1 : St.realms = s.realms := by rw [hSt]; rfl
  have gO1 : ∀ o, St.objEntry o = s.objEntry o := by intro o; rw [hSt]; js_norm
  have gB1 : ∀ x, x ≠ JSStr.ofString "workInProgress" → bG[x]? = bG[x]? := fun _ _ => rfl
  have gV1 : ∀ e, e < s.envs.size → St.envEntry e = s.envEntry e := by
    intro e he; rw [hSt]; js_norm [he, Nat.ne_of_lt he, Ne.symm (Nat.ne_of_lt he), Nat.lt_succ_of_lt he]
  have gF0 : Frame {} s St := by
    rw [hSt]; frame_go' [hG, pP_G1, pP_ne, Ne.symm pP_ne, hGe]
  have gFS1 : Frame (Logic.Footprint.union (fpB d.env C1 H0 Q RSI X) ⟨[(d.env, "workInProgress")], [(C1, .str "memoizedProps")], false⟩) s St := by
    rw [hSt]; frame_go' [hG, pP_G1, pP_ne, Ne.symm pP_ne, hGe]
  refine wp_mono (hcBW St _  gF0 (Nat.le_trans (by decide) gF1) ) ?_
  clear hcBW
  intro v1 w1 h1 ⟨C, hv1, hF1, hfu1, hh1, hr1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    xret, hch, hCch, hC1l1, hC1f1, hRH1, hCk1', hCb1, hCge1, ⟨F, hNP1⟩, ⟨bmB, hbmB, ⟨bdD, hbdD, hbdDm, hbdDi⟩, ⟨bdT1, hbdT1, hbdT1m, hbdT1i⟩, ⟨bdS1, hbdS1, hbdS1m, hbdS1i, ⟨bdL1, hbdL1, hbdL1m, hbdL1i⟩, ⟨bdF1, hbdF1, hbdF1m, hbdF1i⟩⟩⟩⟩
  subst hv1 hh1
  have hw1K := envEntry_frame hF1 (e := s.envs.size) (by rw [gE1']; exact Nat.lt_succ_self _)
    (by simp [fpB, ReactUpdateFunction.fpUF, pP_ne, Ne.symm pP_ne])
  rw [hSt] at hw1K
  try simp only [js_simp, ↓reduceIte, pP_ne, Ne.symm pP_ne] at hw1K
  obtain ⟨bw, hbw, hbwx⟩ := declLike_frame hF1 (e := d.env) (Nat.lt_of_lt_of_le hG gE1) gG1
  have hbwe : bw = bmB := by rw [hbw] at hbmB; cases hbmB; rfl
  subst hbwe
  have FW1 := frame_extend' gFS1 hF1 (fun q hq _ => by simp only [Logic.Footprint.union, List.mem_append]; exact Or.inl hq)
    (fun q hq _ => by simp only [Logic.Footprint.union, List.mem_append]; exact Or.inl hq) (fun _ => rfl)
  clear hSt
  have z1 : s.heap.size ≤ w1.heap.size := Nat.le_trans gZ1 hF1.heap_le
  have E1 : s.envs.size + 1 ≤ w1.envs.size := Nat.le_trans (Nat.le_of_eq gE1'.symm) hF1.envs_le
  have hC1pp1 : (w1.objEntry C1).props.get? (.str "pendingProps") = some (.data (.obj Pp) ppw ppe ppc) := by
    rw [props_frame hF1 (Nat.lt_of_lt_of_le hC1 gZ1) (by simpa using hC1fp _ (by simp)), gO1]; exact hC1pp
  have hC1mp1 : (w1.objEntry C1).props.get? (.str "memoizedProps") = some (.data mpv true mpe' mpc') := by
    rw [props_frame hF1 (Nat.lt_of_lt_of_le hC1 gZ1) (by simpa using hC1fp _ (by simp)), gO1]; exact hC1mp
  have hC1k1 : (w1.objEntry C1).kind.isPlain = true := by rw [kind_frame hF1 (Nat.lt_of_lt_of_le hC1 gZ1), gO1]; exact hC1k
  have hbWIP : bw[JSStr.ofString "workInProgress"]? = some bdWIP := by rw [hbwx _ hWIPfp]; exact hGWIP
  try simp only [js_simp] at hfu1
  subst hPp
  js [hw1K, hbw, hbWIP, hGWIPm, hC1pp1, hC1mp1, hC1k1, Nat.lt_of_lt_of_le hC1 z1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) E1,
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) E1), Nat.lt_of_lt_of_le pP_G1 E1,
    Nat.ne_of_gt (Nat.lt_of_lt_of_le pP_G1 E1), hG, pP_G1, pP_ne, Ne.symm pP_ne, pP_n, pP_v, pP_l, pP_a, FDI.fdiCtx, Sem.inner]
  refine ⟨?_, by omega, ?_, ?_⟩
  · clear hF1 gFS1
    first | refine frame_restore ?_ s | skip
    refine frame_setEnv_with_in (frame_setProp_in (frame_setEnv_new FW1 (Nat.le_refl _) _) hC1
      (k := PropKey.str (JSStr.ofString "memoizedProps")) (by simp [Logic.Footprint.union]) _) hG ?_ (by rw [hbw]; rfl) (by simp [Logic.Footprint.union]) _
    js_norm [hG, Nat.lt_of_lt_of_le pP_G1 E1, pP_ne, Ne.symm pP_ne, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) E1, Nat.ne_of_gt (Nat.lt_of_lt_of_le pP_G1 E1), Ne.symm (Nat.ne_of_gt (Nat.lt_of_lt_of_le pP_G1 E1)), Nat.lt_of_lt_of_le hC1 z1]
  · exact ⟨_, rfl, ⟨{ bdWIP with value := some (.obj X) }, by simp [Std.HashMap.getElem?_modify, hbWIP], rfl, hGWIPm⟩,
      ⟨bdD, by simp [Std.HashMap.getElem?_modify, hbdD], hbdDm, hbdDi⟩,
      ⟨bdT1, by simp [Std.HashMap.getElem?_modify, hbdT1], hbdT1m, hbdT1i⟩,
      ⟨bdS1, by simp [Std.HashMap.getElem?_modify, hbdS1], hbdS1m, hbdS1i,
        ⟨bdL1, by simp [Std.HashMap.getElem?_modify, hbdL1], hbdL1m, hbdL1i⟩, ⟨bdF1, by simp [Std.HashMap.getElem?_modify, hbdF1], hbdF1m, hbdF1i⟩⟩⟩
  · refine ⟨C, ?_⟩
    have hmc : PropKey.str (JSStr.ofString "memoizedProps") ≠ PropKey.str (JSStr.ofString "children") := by decide
    have hml : PropKey.str (JSStr.ofString "memoizedProps") ≠ PropKey.str (JSStr.ofString "lanes") := by decide
    have hmf : PropKey.str (JSStr.ofString "memoizedProps") ≠ PropKey.str (JSStr.ofString "flags") := by decide
    have hXr1 : ∀ k, (w1.objEntry X).props.get? k = (w1.objEntry X).props.get? k := fun _ => rfl
    have hCC1 : C1 ≠ C := Nat.ne_of_lt (Nat.lt_of_lt_of_le hC1 (Nat.le_trans gZ1 hCge1))
    all_goals (repeat' apply And.intro)
    all_goals try (refine ⟨F, ?_⟩; unfold ReactNewProps.NewProps; repeat' apply And.intro)
    all_goals first | exact Nat.le_trans gZ1 hCge1 |
      (simp [js_simp, Nat.lt_of_lt_of_le hC1 z1, dRC, Ne.symm dRC]; exact hRH1) | (js_norm [hRH1, dRC, Ne.symm dRC]; done) | (simp [js_simp, Nat.lt_of_lt_of_le hC1 z1, PropMap.get?_insert_ne _ _ _ _ hml, PropMap.get?_insert_ne _ _ _ _ hmf, hC1l1, hC1f1]; done) | (js_norm [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, xret, hch, hCch, hCk1', hCb1, dXC1, Ne.symm dXC1, Nat.lt_of_lt_of_le hC1 z1]; done) | skip
    all_goals (by_cases hc : C1 = C ∧ C < w1.heap.size <;> first | exact absurd hc.1 hCC1 | ((try simp only [hc, ite_true, ite_false]) <;> simp [js_simp, PropMap.get?_insert_ne _ _ _ _ hmc, hCch, hCk1', hCC1, hNP1.2.1, hNP1.2.2.1, hNP1.2.2.2.1, hNP1.2.2.2.2.1, hNP1.2.2.2.2.2.2.1, hNP1.2.2.2.2.2.2.2.1, hNP1.2.2.2.2.2.2.2.2]))

end

end ReactUnitCounter
