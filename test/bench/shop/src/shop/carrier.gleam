import tazuna.{type Id}

/// A parcel the carrier is asked to collect.
pub type Parcel {
  Parcel(order: Id, address: String, items: Int)
}

pub type Label {
  Label(tracking: String)
}

pub type BookingRefused {
  Unserviceable
  CarrierBusy
}

/// The carrier's scans of a parcel as it travels.
pub type Scan {
  OutForDelivery(tracking: String)
  DeliveredTo(tracking: String)
  ReturnedToSender(tracking: String)
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "carrier", declarations: [
    tazuna.declare_external_command(book()),
    tazuna.declare_source(scan_events()),
  ])
}

pub fn book() -> tazuna.ExternalCommand(Parcel, Label, BookingRefused) {
  tazuna.external_command(name: "book")
}

pub fn scan_events() -> tazuna.Source(Scan) {
  tazuna.source(name: "scan")
}
