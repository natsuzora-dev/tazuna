import { useMutation, useQueryClient } from "@tanstack/react-query";
import { createFileRoute } from "@tanstack/react-router";
import { CircleAlert, CircleCheck } from "lucide-react";
import { type FormEvent, type ReactNode, useState } from "react";
import { Alert, AlertDescription } from "@/components/ui/alert";
import { Badge } from "@/components/ui/badge";
import { Button } from "@/components/ui/button";
import { Card, CardContent, CardDescription, CardFooter, CardHeader, CardTitle } from "@/components/ui/card";
import { Input } from "@/components/ui/input";
import { Label } from "@/components/ui/label";
import { body, inventoryApi, money, ordersApi, paymentsApi } from "../api.ts";

export const Route = createFileRoute("/staff")({ component: Staff });

function Staff() {
  return (
    <div className="grid gap-6">
      <h1 className="text-2xl font-semibold tracking-tight">Staff</h1>
      <div className="grid gap-4 md:grid-cols-2 lg:grid-cols-3">
        <SetPrice />
        <Restock />
        <PaymentLookup />
      </div>
    </div>
  );
}

function StaffForm(props: {
  name: string;
  title: string;
  description: string;
  submit: string;
  onSubmit: () => void;
  result: ReactNode;
  error: Error | null;
  children: ReactNode;
}) {
  const submit = (event: FormEvent) => {
    event.preventDefault();
    props.onSubmit();
  };
  return (
    <form onSubmit={submit} aria-label={props.name}>
      <Card className="h-full">
        <CardHeader>
          <CardTitle>
            <h2>{props.title}</h2>
          </CardTitle>
          <CardDescription>{props.description}</CardDescription>
        </CardHeader>
        <CardContent className="grid flex-1 content-start gap-4">
          {props.children}
          {props.result && (
            <Alert>
              <CircleCheck aria-hidden />
              <AlertDescription role="status" className="text-foreground">
                {props.result}
              </AlertDescription>
            </Alert>
          )}
          {props.error && (
            <Alert variant="destructive">
              <CircleAlert aria-hidden />
              <AlertDescription>{props.error.message}</AlertDescription>
            </Alert>
          )}
        </CardContent>
        <CardFooter>
          <Button type="submit" className="w-full">
            {props.submit}
          </Button>
        </CardFooter>
      </Card>
    </form>
  );
}

function Field(props: { id: string; label: string; children: ReactNode }) {
  return (
    <div className="grid gap-1.5">
      <Label htmlFor={props.id}>{props.label}</Label>
      {props.children}
    </div>
  );
}

function SetPrice() {
  const queryClient = useQueryClient();
  const [sku, setSku] = useState("");
  const [price, setPrice] = useState("");
  const save = useMutation({
    mutationFn: () => ordersApi.prices.$post({ json: { sku, price: Math.round(Number(price) * 100) } }).then(body),
    onSuccess: () => queryClient.invalidateQueries({ queryKey: ["prices"] }),
  });
  return (
    <StaffForm
      name="Set price"
      title="Set a price"
      description="Sets the price customers pay for a product."
      submit="Save price"
      onSubmit={() => save.mutate()}
      result={save.data && `${save.data.sku} costs ${money(save.data.price)}`}
      error={save.error}
    >
      <Field id="price-sku" label="SKU">
        <Input id="price-sku" value={sku} onChange={(event) => setSku(event.target.value)} />
      </Field>
      <Field id="price" label="Price">
        <Input id="price" inputMode="decimal" value={price} onChange={(event) => setPrice(event.target.value)} />
      </Field>
    </StaffForm>
  );
}

function Restock() {
  const queryClient = useQueryClient();
  const [sku, setSku] = useState("");
  const [units, setUnits] = useState("");
  const receive = useMutation({
    mutationFn: () => inventoryApi.deliveries.$post({ json: { sku, units: Number(units) } }).then(body),
    onSuccess: () => queryClient.invalidateQueries({ queryKey: ["stock"] }),
  });
  return (
    <StaffForm
      name="Receive a delivery"
      title="Receive a delivery"
      description="Adds the delivered units to the stock on hand."
      submit="Add to stock"
      onSubmit={() => receive.mutate()}
      result={receive.data && `${receive.data.onHand} ${receive.data.sku} on hand`}
      error={receive.error}
    >
      <Field id="delivery-sku" label="SKU">
        <Input id="delivery-sku" value={sku} onChange={(event) => setSku(event.target.value)} />
      </Field>
      <Field id="units" label="Units">
        <Input id="units" inputMode="numeric" value={units} onChange={(event) => setUnits(event.target.value)} />
      </Field>
    </StaffForm>
  );
}

const paymentLabels = {
  charging: "Charging",
  unwanted: "Charging, then refund",
  captured: "Captured",
  declined: "Declined",
  refunded: "Refunded",
  skipped: "Never charged",
} as const;

function PaymentLookup() {
  const [orderId, setOrderId] = useState("");
  const lookup = useMutation({
    mutationFn: () => paymentsApi.payments[":orderId"].$get({ param: { orderId } }).then(body),
  });
  return (
    <StaffForm
      name="Find a payment"
      title="Find a payment"
      description="Looks up the payment for an order by its id."
      submit="Find"
      onSubmit={() => lookup.mutate()}
      result={
        lookup.data && (
          <span className="flex flex-wrap items-center gap-2">
            {lookup.data.amount !== null && money(lookup.data.amount)}{" "}
            <Badge variant="outline">{paymentLabels[lookup.data.status]}</Badge>
          </span>
        )
      }
      error={lookup.error}
    >
      <Field id="payment-order" label="Order">
        <Input id="payment-order" value={orderId} onChange={(event) => setOrderId(event.target.value)} />
      </Field>
    </StaffForm>
  );
}
