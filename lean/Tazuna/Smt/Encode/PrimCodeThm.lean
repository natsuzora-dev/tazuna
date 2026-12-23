import Tazuna.Smt.Encode.PrimScalars
import Tazuna.Smt.Encode.PrimBags
import Tazuna.Smt.Encode.PrimTables
import Tazuna.Smt.Encode.PrimRequests

/-! A built-in's code stands for it, exactly where the call fits. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {M : SolverModel} {L : Layout T} {t : TermTable}

theorem primCode_ok (p : Prim) : PrimOk T M L p := by
  cases p
  case length => exact length_ok
  case dateFromEpochDay => exact dateFromEpochDay_ok
  case durationMilliseconds => exact durationMilliseconds_ok
  case dateAddDays => exact dateAddDays_ok
  case durationAdd => exact durationAdd_ok
  case instantAdd => exact instantAdd_ok
  case dateDaysBetween => exact dateDaysBetween_ok
  case instantDiff => exact instantDiff_ok
  case instantIsBefore => exact instantIsBefore_ok
  case instantIsAfter => exact instantIsAfter_ok
  case durationSeconds => exact durationSeconds_ok
  case durationMinutes => exact durationMinutes_ok
  case durationHours => exact durationHours_ok
  case fresh => exact fresh_ok
  case outsideId => exact outsideId_ok
  case bagSize => exact bagSize_ok
  case tableSize => exact tableSize_ok
  case bagCount => exact bagCount_ok
  case bagAny => exact bagAny_ok
  case bagAll => exact bagAll_ok
  case bagSum => exact bagSum_ok
  case bagFilter => exact bagFilter_ok
  case tableCount => exact tableCount_ok
  case tableAny => exact tableAny_ok
  case tableAll => exact tableAll_ok
  case tableFilter => exact tableFilter_ok
  case bagMap => exact bagMap_ok
  case tableMap => exact tableMap_ok
  case tableKeys => exact tableKeys_ok
  case tableValues => exact tableValues_ok
  case bagMinBy => exact bagMinBy_ok
  case bagMaxBy => exact bagMaxBy_ok
  case bagInsert => exact bagInsert_ok
  case bagContains => exact bagContains_ok
  case tableNew => exact tableNew_ok
  case tableRemove => exact tableRemove_ok
  case tableInsert => exact tableInsert_ok
  case bagFromList => exact bagFromList_ok
  case tableFromList => exact tableFromList_ok
  case require => exact require_ok
  case tableGet => exact tableGet_ok
  case tableLookup => exact tableLookup_ok
  case externalCommand => exact externalCommand_ok
  case command => exact command_ok
  case ownCommand => exact ownCommand_ok
  case query => exact query_ok
  case ownQuery => exact ownQuery_ok
  case outside => exact outside_ok
  case externalQuery => exact externalQuery_ok
  case rule => exact rule_ok
  case requestExternalCommand => exact requestExternalCommand_ok
  case requestExternalQuery => exact requestExternalQuery_ok
  case requestCommand => exact requestCommand_ok
  case requestQuery => exact requestQuery_ok
  all_goals intro pl args hp t s h; simp [primCode] at h

end Tazuna.Smt
