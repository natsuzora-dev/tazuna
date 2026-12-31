//// The tax service quotes the tax on a checkout. Tax rates change by law
//// and region, so the shop asks instead of computing.

import shop/shared.{type Country}
import tazuna.{type Id, type Past, type Rule, type Topic}
import tazuna/bag
import tazuna/instant.{type Instant}

/// The goods and shipping in cents that a checkout to `country` pays tax on.
pub type TaxRequest {
  TaxRequest(order: Id, country: Country, goods: Int, shipping: Int)
}

pub type TaxQuote {
  TaxQuote(asked: TaxRequest, tax: Int)
}

pub fn requests() -> Topic(TaxRequest) {
  tazuna.topic()
}

pub fn quotes() -> Topic(TaxQuote) {
  tazuna.topic()
}

/// It may never answer, so it owes no deadline.
pub fn external() -> tazuna.External {
  tazuna.external(
    "tax_service",
    inputs: [tazuna.receives(from: requests())],
    outputs: [
      tazuna.sends(to: quotes(), promises: [
        only_what_was_asked(),
        no_tax_is_negative(),
      ]),
    ],
    deadlines: [],
  )
}

fn only_what_was_asked() -> Rule(fn(TaxQuote, Instant, Past) -> Bool) {
  tazuna.rule(fn(quote: TaxQuote, _sent_at, past) {
    bag.any(tazuna.history(past, requests()), satisfying: fn(sent) {
      sent.message == quote.asked
    })
  })
}

fn no_tax_is_negative() -> Rule(fn(TaxQuote, Instant, Past) -> Bool) {
  tazuna.rule(fn(quote: TaxQuote, _sent_at, _past) { quote.tax >= 0 })
}
