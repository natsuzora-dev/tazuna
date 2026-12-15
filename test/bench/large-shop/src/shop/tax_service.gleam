//// The tax service, an external that quotes the tax on a checkout. Tax
//// rates change by law and region, so the shop asks instead of computing.

import shop/orders
import tazuna

/// The goods and shipping in cents that a checkout to `country` pays tax on.
pub type TaxRequest {
  TaxRequest(country: orders.Country, goods: Int, shipping: Int)
}

pub type TaxQuote {
  TaxQuote(tax: Int)
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "tax_service", declarations: [
    tazuna.declare_external_query(quote()),
  ])
}

pub fn quote() -> tazuna.ExternalQuery(TaxRequest, TaxQuote) {
  tazuna.external_query(ensures: fn(_request: TaxRequest, quote: TaxQuote) {
    quote.tax >= 0
  })
}
